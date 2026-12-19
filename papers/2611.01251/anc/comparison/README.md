# Conditional comparison with the genuine Goldbach row

The paper uses the integrated upper mass of rough odd composite factor boxes in the true row. Its switched coefficient is 3.440568. Both the classical and the switched bounds assume the centred twisted estimate for the genuine source. The notes here give the arithmetic comparison, frequency integral and the subsequent spatial estimate conditioned on the largest small factor. The four-tent profile, its zero first mean and the variation bound are proved in the [odd-profile estimate](ODD_PROFILE_WINDOW.md). The programs below use only files in this package and mpmath.

~~~~~~sh
cd comparison/checks
python3 spatial23_verify.py spline23_12000.json 12000 33/2 --q 3/5 --mesh 10
python3 maximum23_verify.py spline23_12000.json 11500 33/2 3/5 .60,.77,.91,1,1,1 --mesh 10
~~~~~~

The rational spline satisfies the two core boundary identities. Both programs print outward enclosures for the variation and the relative error. [Spatial argument](SPATIAL_WINDOW23.md) · [Largest-factor refinement](MAXIMUM_WINDOW23.md)

For the two classical-coefficient results use the same working directory and these commands.

~~~~~~sh
python3 maximum23_verify.py spline23_15900.json 32768 33/2 3/5 .55,.74,.89,.98,1,1 --mesh 10
python3 maximum23_verify.py spline23_15900.json 40000 33/2 3/5 .54,.73,.89,.98,1,1 --mesh 10
~~~~~~

The interval certificates of the odd-profile estimate run from the same working directory with the following command, in about 8 seconds.

~~~~~~sh
python3 odd_profile_certificate.py
~~~~~~
