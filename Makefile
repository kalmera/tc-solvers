DUNE ?= dune
ROCQ ?= rocq
ROCQ_JOBS ?= 2
# check-generated redirects all generated OCaml to an empty directory.
GEN_ROOT := .
OCAML_OUT := $(GEN_ROOT)/ocaml
.DEFAULT_GOAL := all
.PHONY: all check check-proofs check-generated proofs rocq proof-tests clean
.PHONY: extract regenerate goblint-solvers goblint-adapters library ocaml test

all: regenerate
	$(MAKE) test

RocqMakefile: _RocqProject
	$(ROCQ) makefile -f _RocqProject -o $@

# Keep concrete examples separate from the generic public theorem files.
ROCQ_SOURCES := $(filter %.v,$(shell cat _RocqProject))
PROOF_TESTS := $(foreach file,$(ROCQ_SOURCES),$(if $(findstring /tests/,$(file)),$(file)))
PROOF_SOURCES := $(filter-out $(PROOF_TESTS) rocq/extraction/%.v,$(ROCQ_SOURCES))
PROOF_MODULES := $(subst /,.,$(patsubst rocq/%.v,TcSolvers.%,$(PROOF_SOURCES) $(PROOF_TESTS)))

proofs rocq: RocqMakefile
	$(MAKE) -j$(ROCQ_JOBS) -f RocqMakefile $(PROOF_SOURCES:.v=.vo)
proof-tests: proofs
	$(MAKE) -j$(ROCQ_JOBS) -f RocqMakefile $(PROOF_TESTS:.v=.vo)
check-proofs: proof-tests
	$(ROCQ) check -silent -Q rocq TcSolvers $(PROOF_MODULES)

# Rocq resolves the extraction directory relative to its working directory.
extract: proofs
	mkdir -p "$(OCAML_OUT)/extracted"
	cd "$(GEN_ROOT)" && for source in $(filter rocq/extraction/%.v,$(ROCQ_SOURCES)); do \
		$(ROCQ) compile -Q "$(CURDIR)/rocq" TcSolvers "$(CURDIR)/$$source" || exit 1; \
	done
	python3 tools/mark_generated.py "$(OCAML_OUT)/extracted"
regenerate goblint-solvers: extract
	$(MAKE) goblint-adapters
	$(MAKE) library
library:
	python3 ocaml/library/generate.py "$(OCAML_OUT)"
goblint-adapters:
	sh ocaml/adapters/goblint/generate_goblint_slrtc_solvers.sh "$(OCAML_OUT)"
	cp ocaml/adapters/goblint/goblint_slrtc_register.ml "$(OCAML_OUT)/adapters/goblint/generated/slrtc_register.ml"
	python3 tools/mark_generated.py "$(OCAML_OUT)/adapters/goblint/generated"

ocaml:
	$(DUNE) build @install
	$(DUNE) runtest examples
test: ocaml
	$(DUNE) runtest tests
	python3 -m unittest discover -s tests/install -p 'test_*.py'
check-generated: proofs
	python3 tools/check_generated.py "$(MAKE)"
check: check-proofs check-generated test

clean:
	if test -f RocqMakefile; then $(MAKE) -f RocqMakefile clean; fi
	$(DUNE) clean
