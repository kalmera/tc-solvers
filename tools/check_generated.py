"""Compare checked-in OCaml with a fresh generation, including the file list."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
DIRECTORIES = ('ocaml/extracted', 'ocaml/adapters/goblint/generated', 'ocaml/library/generated')


def sources(root):
    # The extraction directory also contains a handwritten README and Dune file.
    return {path.relative_to(root) for directory in DIRECTORIES
            for path in (root / directory).rglob('*') if path.suffix in ('.ml', '.mli')}


def differences(checkout, fresh):
    existing = sources(checkout)
    expected = sources(fresh)
    for path in sorted(expected - existing):
        yield f'Missing: {path}'
    for path in sorted(existing - expected):
        yield f'Obsolete: {path}'
    for path in sorted(existing & expected):
        if (checkout / path).read_bytes() != (fresh / path).read_bytes():
            yield f'Changed: {path}'


def main():
    make = sys.argv[1] if len(sys.argv) > 1 else 'make'
    with tempfile.TemporaryDirectory(prefix='tc-solvers-') as tmp:
        subprocess.run([make, 'regenerate', f'GEN_ROOT={tmp}'], cwd=ROOT, check=True)
        mismatches = list(differences(ROOT, Path(tmp)))
    if mismatches:
        raise SystemExit('\n'.join(mismatches) +
                         '\nRun make regenerate and review any obsolete files.')
    print('Generated sources match a fresh regeneration.')


if __name__ == '__main__':
    main()
