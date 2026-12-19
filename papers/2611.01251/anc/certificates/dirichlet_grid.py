"""Rational empty-row obstruction for every shifted-Dirichlet lift of a grid fake."""
from fractions import Fraction as F
from math import factorial

def necessary_cap(M,floor):
    delta=F(2,M+2)
    coeff=[F(0)]+[F(factorial(j-1),j**j) if j>=floor else F(0) for j in range(1,M+1)]
    column=[F(1)]+[F(0)]*M
    total=F(0)
    for k in range(1,1+M//floor):
        column=[sum((column[n-j]*coeff[j] for j in range(floor,n+1)),F(0)) for n in range(M+1)]
        if k>=3 and k%2:
            total+=delta**(k-1)/factorial(k)*column[M]
    cost=F(M**(M+1),factorial(M))*total
    assert M%2==0
    contamination=F(M,2**(M//2))*sum(F(1,j) for j in range(1,M+1))
    cap=1+(1-contamination)/cost
    print('M',M,'grid floor',floor,'maximum slack',delta)
    print('empty-row coefficient',cost,'upper to 1e-8',-((-cost*10**8)//1)/10**8)
    print('overlap upper',contamination,'necessary cap lower',cap)
    print('rounded down to 1e-5',(cap*100000//1)/100000,flush=True)
    return cap

if __name__=='__main__':
    for M,floor in [(36,1),(60,2),(72,2),(108,3)]:
        necessary_cap(M,floor)
