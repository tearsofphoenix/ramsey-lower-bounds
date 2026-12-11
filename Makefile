CC = cc
CFLAGS = -O3 -Wall -Wextra

.PHONY: all verifiers solvers verify lean paper clean

all: verifiers solvers

verifiers: verifiers/verify_bbmc verifiers/verify_ostergard verifiers/verify_recolor

solvers: src/thin src/tabu_ram4 src/lazy_extend src/extend_H_sa src/find_M2

verifiers/verify_bbmc: verifiers/verify_bbmc.c
	$(CC) $(CFLAGS) -o $@ $<

verifiers/verify_ostergard: verifiers/verify_ostergard.c
	$(CC) $(CFLAGS) -o $@ $<

verifiers/verify_recolor: verifiers/verify_recolor.c
	$(CC) $(CFLAGS) -o $@ $<

src/thin: src/thin.c
	$(CC) $(CFLAGS) -o $@ $<

src/tabu_ram4: src/tabu_ram4.c
	$(CC) $(CFLAGS) -o $@ $<

src/lazy_extend: src/lazy_extend.c
	$(CC) $(CFLAGS) -o $@ $<

src/extend_H_sa: src/extend_H_sa.c
	$(CC) $(CFLAGS) -o $@ $<

src/find_M2: src/find_M2.c
	$(CC) $(CFLAGS) -o $@ $<

verify: verifiers
	python3 verifiers/verify.py

lean:
	cd lean && lake build

paper:
	cd paper && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex

clean:
	rm -f verifiers/verify_bbmc verifiers/verify_ostergard verifiers/verify_recolor src/thin src/tabu_ram4 src/lazy_extend src/extend_H_sa src/find_M2
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc
