CC = cc
CFLAGS = -O3 -Wall -Wextra

.PHONY: all verifiers solvers verify lean paper clean

all: verifiers solvers

verifiers: verifiers/verify_bbmc verifiers/verify_ostergard

solvers: src/thin src/tabu_ram4

verifiers/verify_bbmc: verifiers/verify_bbmc.c
	$(CC) $(CFLAGS) -o $@ $<

verifiers/verify_ostergard: verifiers/verify_ostergard.c
	$(CC) $(CFLAGS) -o $@ $<

src/thin: src/thin.c
	$(CC) $(CFLAGS) -o $@ $<

src/tabu_ram4: src/tabu_ram4.c
	$(CC) $(CFLAGS) -o $@ $<

verify: verifiers
	python3 verifiers/verify.py

lean:
	cd lean && lake build

paper:
	cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex

clean:
	rm -f verifiers/verify_bbmc verifiers/verify_ostergard src/thin src/tabu_ram4
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc
