# Replay of the finite examples

The article is *Sharp asymptotics for vertex isoperimetry on the permutahedron* by Wren Aquila. The table in Section 8.5 records explicit strict improvements on balls. No numerical calculation enters a theorem.

## Run

Use Python 3.10 or later. The program uses only the standard library and no data files. From the directory containing this guide run

```sh
python3 -I -B check.py
```

A successful run exits with status zero and prints

```text
n k size closed_ball closed_example
4 1 4 9 8
5 2 14 29 28
6 3 49 98 96
6 4 98 169 168
6 10 622 671 670
7 4 174 343 342
Radius-one tie 5 14 3
Radius-one tie 6 20 3
All four-sets 4 10626 4 6
All four-sets 5 8214570 8 570
PASS
```

## Checks

* Each of the first six rows gives the alphabet size, radius, common input size and two closed neighbourhood sizes. The program constructs each ball by enumerating words and counting inverted pairs. It constructs the competing families from the stated generators by closing under the interchange of any inverted pair. For five letters it also checks the two lists of changes to the input and to its closed neighbourhood in the text. The dense six-letter example is the complement of the closed neighbourhood after adding `125364` to the radius-three example.
* Closed neighbourhoods are computed by set union over all adjacent swaps, including the input. Only these counts are needed to show a strict improvement. The table makes no assertion that every example achieves a minimum.
* Each tie row gives the alphabet size, common closed size and maximum internal degree of the competing family in Section 8.4.
* Each final enumeration row gives the alphabet size, number of four-element subsets tested, least **outer** boundary size and number attaining it. This independently checks the two smallest dimensions of the size-four calculation in Section 8.1. All subsets are visited without symmetry reductions. Each closed neighbourhood of a single word is stored as a bit mask. Take a bitwise union of four such masks, count its set bits and subtract four.

To verify the files from the parent directory, run `sha256sum -c FREEZE.sha256`. To build the article in a writable copy, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times there. The article has its bibliography in the source.
