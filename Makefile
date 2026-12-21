SHELL := /bin/sh
DOC := Closed_ideals
LATEX := pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode
PYTHON ?= python3
REPO := https://github.com/tomaszkania/closed-ideals-of-Bl1oplusc0

.PHONY: all paper check lean example update-pdf clean

all: paper

paper: build/$(DOC).pdf

build/$(DOC).pdf: paper/$(DOC).tex Makefile
	mkdir -p build
	cd paper && $(LATEX) -output-directory=../build $(DOC).tex
	cd paper && $(LATEX) -output-directory=../build $(DOC).tex

lean:
	lake build

example:
	$(PYTHON) -B examples/fano.py
	$(PYTHON) -B -m unittest discover -s examples -p 'test_*.py' -v

check: paper example
	@if grep -Ei 'undefined (references|citations)|multiply defined|Rerun to get|Overfull .[hv]box|^! ' build/$(DOC).log; then exit 1; fi
	@set -e; for pdf in paper/$(DOC).pdf build/$(DOC).pdf; do \
		pdfinfo "$$pdf" | grep -Eq '^Author: +Kevin Beanland and Tomasz Kania$$'; \
		pdfinfo -url "$$pdf" | grep -Fq '$(REPO)'; \
		pdffonts "$$pdf" | grep -q 'EUSM'; \
		pdffonts "$$pdf" | grep -q 'CMSS'; \
		pdftotext -layout "$$pdf" build/text.txt; \
		grep -Fq 'Theorem A.' build/text.txt; \
		grep -Fq 'Theorem B.' build/text.txt; \
		grep -Fq 'Theorem C.' build/text.txt; \
		if grep -F '??' build/text.txt; then exit 1; fi; \
	done
	@echo "Both PDFs and the finite example passed the checks."

update-pdf: paper
	cp build/$(DOC).pdf paper/$(DOC).pdf

clean:
	rm -rf build
