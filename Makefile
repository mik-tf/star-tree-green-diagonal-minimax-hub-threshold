PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := star-tree-green-diagonal-minimax-hub-threshold.pdf

.PHONY: all check c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check: results/verify.txt

results/verify.txt: code/verify.py
	@mkdir -p results
	$(PYTHON) -B code/verify.py --boundary-out results/boundary_scan.txt > results/verify.txt
	@tail -n 5 results/verify.txt

c99: code/certify_star_minimax.c code/run_c99.sh
	bash code/run_c99.sh

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/Challenge.lean lean/AxiomsCheck.lean lean/StarTreeGreenMinimax lean/StarTreeGreenMinimax.lean lean/lakefile.lean lean/lean-toolchain results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
