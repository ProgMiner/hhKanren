TEX = xelatex
BIB = bibtex
FLAGS = -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error

.PHONY: all clean

all: article.pdf

article.pdf: article.tex references.bib $(wildcard sections/*.tex) Makefile
	$(TEX) $(FLAGS) article.tex
	$(BIB) article
	$(TEX) $(FLAGS) article.tex
	$(TEX) $(FLAGS) article.tex

.DELETE_ON_ERROR:

clean:
	rm -f article.aux article.bbl article.blg article.log article.out article.pdf article.toc article.xdv
