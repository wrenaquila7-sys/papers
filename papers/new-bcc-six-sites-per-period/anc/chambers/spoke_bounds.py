from math import isqrt

# Units of 1/N in all lengths. Floor p using hp >= sqrt(1024/45).
N=10**5
peak=[0]*4
for i in range(N,2*N):
    r=1+isqrt((4*N*N-i*i)//4)
    R=N+r
    p=isqrt(1024*N**4//(45*(i+1)**2))
    if p>2*R:continue
    V=4*R*R-p*p
    assert 1000*V<365*4*N*N
    assert 2*R-p<250*N//1000
    assert 1000*R<545*p
    # H >= 6 S / (2 h R)

    assert 483**2 * 36*1024*N**6 > 4*R**4*(i+1)**2*125*1000**2
    assert V<=N*N or 4*N*N-(i+1)**2>4*38000**2
    for j,num in enumerate([V*1000000//(4*N*N), (2*R-p)*1000000//(2*N),R*1000000//p,i]):
        peak[j]=max(peak[j],num)
print('Pass. Maxima x 10^6, last h-index',*peak)
