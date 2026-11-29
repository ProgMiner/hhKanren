# Keep coq_makefile's output separate from this hand-written entry point.
.DEFAULT_GOAL := all
# Separate recursive makes must not race while updating coq_makefile's deps.
.NOTPARALLEL:

VO_TARGETS := $(patsubst %.v,%.vo,$(filter %.v,$(shell sed '/^[[:space:]]*\#/d' _CoqProject)))
TEST_TARGETS := $(filter tests/%,$(VO_TARGETS))
PRODUCTION_TARGETS := $(filter-out tests/%,$(VO_TARGETS))
PRODUCTION_SOURCES := $(PRODUCTION_TARGETS:.vo=.v)
PRODUCTION_GLOBS := $(PRODUCTION_TARGETS:.vo=.glob)
COQ_TARGETS := clean cleanall archclean vos vok validate only html mlihtml \
  gallinahtml all.pdf all.ps install uninstall printenv
MODULE_TARGETS := $(VO_TARGETS) $(VO_TARGETS:.vo=.vos) $(VO_TARGETS:.vo=.vok)
.PHONY: all tests docs extraction extraction-smoke extraction-w differential cleaner \
  $(COQ_TARGETS) $(MODULE_TARGETS)

# Build both targets: an existing .vo alone does not guarantee a .glob exists.
docs: Makefile.coq
	+$(MAKE) -f Makefile.coq $(PRODUCTION_GLOBS)
	mkdir -p docs
	coqdoc --html --utf8 -Q . '' --index coqdoc-index \
	  --title 'FOHH: документация Rocq' -d docs $(PRODUCTION_SOURCES)
	cp docs-index.html docs/index.html

Makefile.coq: _CoqProject
	coq_makefile -f _CoqProject -o $@

all: Makefile.coq
	+$(MAKE) -f Makefile.coq $(PRODUCTION_TARGETS)

tests: Makefile.coq
	+$(MAKE) -f Makefile.coq $(TEST_TARGETS)

extraction-smoke: tests/HMWExamples.vo
	sh tests/hmw_extraction_smoke.sh

extraction-w: HM/W/HMWExecution.vo
	sh extraction/build.sh w

extraction: HM/Program/HMProgramExecution.vo HM/W/HMWExecution.vo
	sh extraction/build.sh rule

differential: extraction extraction-w
	cd ../python && PYTHONDONTWRITEBYTECODE=1 \
	  HHKANREN_EXTRACTED=../verification/.extracted/hhkanren \
	  HHKANREN_EXTRACTED_W=../verification/.extracted/hmw \
	  python3 -m unittest -v test_extracted_hm

# Also remove Rocq artifacts left by modules no longer in _CoqProject.
cleaner: cleanall
	@find . -type f -name '*.vo' -delete
	@find . -type f -name '*.vos' -delete
	@find . -type f -name '*.vok' -delete
	@find . -type f -name '*.glob' -delete
	@find . -type f -name '.*.aux' -delete

# Always let the generated makefile check module dependencies and timestamps.
$(COQ_TARGETS) $(MODULE_TARGETS): Makefile.coq
	+$(MAKE) -f Makefile.coq $@
