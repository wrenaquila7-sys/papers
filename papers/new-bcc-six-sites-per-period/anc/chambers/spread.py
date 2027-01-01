from math import isqrt
N=100000
K=1925
for i in range(N,2*N):
    R=N+1+isqrt((4*N*N-i*i)//4)
    # For V > 1/4 we have p*p < 4 R^2 - 1. H >= R + 1.925 suffices.
    assert (4*R*R-N*N)*(i+1)**2*(R+K*100)**2*125<36*1024*N**6
print('H exceeds R+1.925 for every fork.')
