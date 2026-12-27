"""Rational checks of the three columns in Sections 16 to 17 and the joins."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial, isqrt

assert __debug__
def row(s):
    return tuple(map(F, s.split()))

def at(i):
    return lambda *args: F(str(args[i]))

def up(x):
    scale = 10**18
    return F(isqrt(int(x*scale**2)) + 1, scale)

def check(i):
    v = at(i)
    R0, R, n = v(1,1.41,2), v(1.415,2,2.45), v(30,30,35)
    A, d, Kd = v(1.037,3.104,5.15), v(.96,.89,.852), v(.96,1.76,3.64)
    t, K, k = 1/n, R*R, R0*R0
    sig = 1-t
    assert (K-1)/sig <= A and 1-t*A >= d
    assert k*(1-(k-1)/(n-1)) >= Kd and K*(1-(K-1)/(n-1)) >= Kd
    l, L, lp = v(.79,.83,.87), v(.90,.96,.96), v(.62,.45,.26)
    be, Q, lu = v(.65,.61,.55), v(.25,.75,1.4), v(2,.6,.4)
    d0, c0 = v(1.3,1,1), v(.029,.098,.158)
    b0, b1 = v(.56,.52,.50), v(1.1,4,4)
    u, r, a, b = v(.33,.22,.22), v(12,25,50), v(.14,.13,.13), v(8,8,6)
    aT = v(1.183,.893,.67)
    assert 1/R0+up(t) <= aT
    assert up(n/(n-2))+up(F(2))*aT <= 3
    dis = v(8,7,8)
    assert aT+d0*up(t)+3*lu*A <= dis
    delta = v(.030,.099,.159)
    assert c0+v(1.5,1.5,1.5)*(9+dis**2)/10**6 <= delta
    assert delta < Q and 2*sig**2*l**2 > 1
    p1, p = v(.05,.156,.241), v(.05,.105,.167)
    assert delta/(1-up(delta/Q)) <= p1 and delta/(1-p1/(4*Q)) <= p
    bp = v(.25,.36,.36)
    assert up(delta*L*lp/be)+p/(be*k) <= bp
    m2, m4 = v(3.3,3.3,2.60), v(6,6,4.3)
    for ck, moment, bound in ((1,up(F(2)),m2),(up(up(F(5))),up(up(F(24))),m4)):
        assert ck*up(n/(n-2))+bp+d0*up(t)+moment*aT*(L+bp*up(t)) <= bound
    lower = v(.50,.50,.48)
    assert b0-b1*lp*delta/(n*be)-F(5,1000) > lower
    q0, cl, cj = v(.15,.15,.20), v(1000,1000,310), v(200,200,100)
    assert F(3,2)*m2**2/q0**2+2*m2/q0 <= v(770,770,279.5) <= cl
    assert 4*m2 <= cj*q0
    cs, cr, cb = v(2,2,1.5), v(3,3,2), v(2,2,.35)
    H = up(1/(2*Kd))
    co = v(.54,.40,.364)
    assert up(F(24))*H*q0 < co and co*up(1+cs**4) < cs**2-1
    assert cs/(l-bp*up(t)) < cr and (1+cs)/(2*Kd) <= cb
    r2, r4 = v(2.5,2.5,1), v(5,5,1.7)
    assert 10*cs**2 <= 7*Kd*r2**2 and 120*cs**4 <= 7*Kd**2*r4**4
    M2, M4 = m2+r2*q0, m4+r4*q0
    assert 2*(H*up(2*(m2**2+M2**2))+r2) < cj
    g = 2*(2*H*M4*up(up(F(12)))*cs+r2*cs)/sig
    loss = F(3,2)*cb*M2**2+F(9,2)*r2**2+3*M4*r4*cs*up(1/Kd)
    assert g <= v(86,67,25) and loss <= v(276,222,30) and g+loss <= cl
    assert 2*m2*up(K*t/d)/sig+F(3,2)*m2*up(t)/d+F(3,4)*m4**2*up(1+2*t)/d < 40
    cq, ep = v(201.6,230,500.5), v(.461,.503,.523)
    assert 5*r*(1+b*p) <= cq
    assert up(a*(1+b*p))+(cj/10**6+u*cr/1000)*up(cq) <= ep
    z = ep**2/(4*u*(1-u)*(lower-F(1,1000)))
    assert z < v(.49,.74,.831938)
    assert z+cl*cq/10**6 < v(.6916,.970,.987093) < 1
    if i == 2:
        assert cl*cq/10**6 == F(155155,10**6)
        assert z+cq/1000 > 1
    print("Strip", i+1, "costs bounded by", float(z), float(cl*cq/10**6))

    # The right tail, using a positive Taylor sum as a lower bound.
    x, fmin = v(2,2.625,3.25), v(4,4.95,8)
    g0 = v(.64,.195,.055)*(1-2*t)
    assert g0*sum((F(48,100)*x*x)**j/factorial(j) for j in range(32)) >= fmin
    hh, cc, bb = v(.85,2.5,4.5), v(.95,1.05,1.4), v(.85,.93,1.4)
    hneg, betamax = v(.001,0,0), v(.85,.75,.78)
    P, W, J = v(1.7,1.51,2.8), v(14,21,31), v(1.5,1.49,2.1)
    assert fmin-(F('1.00001')+hh+hneg*F('.83')*R)/x-(cc+F('.00001'))*R >= P
    assert 1/x+b*(fmin-F('1.01')/x-betamax*R*(1+F('.83')/x)) >= W
    assert cc*R*(F('.83')/x+u)+(bb+F('.005'))/x <= J
    assert J**2 < a*W*P and R**2 < r*W*P


    # Node bounds to (C16), then quotient and shift bounds.
    node = row(["10.45 291.4 27890 60.71 14370 21.83 5264",
                "99.4 1506 27150 680 11560 720.5 12320",
                ".742 73 13220 8.62 1700 4.36 232"][i])
    glob = row(["30 800 70000 200 40000 60 15000",
                "300 4000 80000 2000 35000 2000 35000",
                "10 200 30000 30 4000 20 600"][i])
    log = (Path(__file__).resolve().parents[1]/'angular'/'results.txt').read_text().splitlines()
    first = log.index(['calib res 192','wider res 224','reach res80 256'][i])+2
    for j, bound in enumerate(node):
        k, name, printed, _, _ = log[first+j].split()
        assert int(k)==j and name=='max'
        assert 0 < F(printed)*(10**12+100) < bound
    assert log[first+7]=='PASS'
    assert all(21*x/10+6 <= y for x,y in zip(node,glob))
    assert any(21*x+6 > y for x,y in zip(node,glob))
    m, B = v(.65,.49,.38), v(.74,1.56,2.11)
    assert A/R <= B
    ratio = F('1.1')/m
    deriv = 2/m+ratio**2
    t0,t1,t2,u0,u1,j0,j1 = (x/1000 for x in glob)
    g0 = (u0+ratio*t0)/(R0*m)
    errors = (t0/m, (t1+B*ratio*t0)/m,
              (t2+2*B*ratio*t1+B**2*(deriv+ratio**2)*t0)/m,
              g0, (u1+ratio*t1+B*deriv*t0)/(R0*m)+B*ratio*g0,
              j0/m, (j1+B*ratio*j0)/m)
    limits = row([".05 2 120 1 100 1 40", ".7 11 250 5 100 5 100", ".03 .7 100 .09 8 .06 2.1"][i])
    for j,(x,y) in enumerate(zip(errors,limits)):
        assert x <= y, (i,j,float(x),float(y))
    # Units are now 10^-9.
    zeta, lo, hi = v(.83,.89,.89), v(.76,.83,.916), v(.91,.96,.945)
    deltaH, deltaC = v(400,200,90), v(1000,82,40)
    assert (F('2000.01')*max(abs(lo-zeta),abs(hi-zeta))+limits[1])/v(.7,.80,1.38) < deltaH
    assert limits[3]+deltaH*v(1.5,.38,.37) < deltaC
    assert limits[2]+deltaH*v(1.6,3.5,2.4) < 999
    assert limits[4]+deltaH*v(3,1.14,.46) < 2000
    assert limits[6]+deltaC*v(.6,.6,.4)*A < 2000
    assert limits[0]+deltaH*(1+F('.83')*R)+1001 < 10000
    assert limits[3]+deltaH*v(1.5,.38,.37)+deltaC < 2000
    assert limits[5]+deltaC*F('.83')*R < v(4000,5000,5000)

def joins():
    assert F('2.45')**2 == F('6.0025')
    assert F('1.41') < F('1.415') and F(31,16) < F('1.415')**2
    for n in range(22,41):
        left = F(13,25) if n <= 34 else F(61,100)
        top = F(13,25) if n < 34 else F(60+(n>=35)+(n>=40),100)
        assert left <= top
        a, b = (416, F(26,25)) if n<=30 else (1600,4) if n<=34 else (2400,6)
        end = F(15,16) if n==31 else 1-F(a//n,400)
        assert left < end and n*(1-end) <= b
    for n,s in ((8000,'.5'), (10000,'.60'), (18600,'.785')):
        assert 1-F(4000,n) <= F(s)
    assert 1-F(1,5) == F('.8')
    assert 1-F(4000,18600) > F('.78')
    print('Joins PASS')

if __name__ == '__main__':
    for i in range(3):
        check(i)
    joins()
    print('PASS')

