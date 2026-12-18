import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('check_generated', ROOT / 'tools/check_generated.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class GeneratedTests(unittest.TestCase):
    def test_compare_contents_and_file_sets(self):
        with tempfile.TemporaryDirectory() as tmp:
            checkout, fresh = Path(tmp) / 'checkout', Path(tmp) / 'fresh'
            for root in (checkout, fresh):
                for directory in checker.DIRECTORIES:
                    (root / directory).mkdir(parents=True)
                (root / 'ocaml/extracted/Simple.ml').write_bytes(b'same')
            (checkout / 'ocaml/extracted/dune').write_text('handwritten')
            self.assertEqual(list(checker.differences(checkout, fresh)), [])

            (fresh / 'ocaml/extracted/Simple.mli').write_bytes(b'new')
            (checkout / 'ocaml/adapters/goblint/generated/old.ml').write_bytes(b'old')
            core = 'ocaml/library/generated/core_simple.ml'
            (fresh / core).write_bytes(b'new')
            (checkout / core).write_bytes(b'old')
            self.assertCountEqual(checker.differences(checkout, fresh), [
                'Missing: ocaml/extracted/Simple.mli',
                'Obsolete: ocaml/adapters/goblint/generated/old.ml',
                'Changed: ' + core,
            ])
            self.assertEqual((checkout / core).read_bytes(), b'old')
