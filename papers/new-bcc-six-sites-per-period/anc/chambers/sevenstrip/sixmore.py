from reinforced import constraints as core
def constraints(w,t,d):
    C=core(w,t,d)
    h,p,H=w[:3]
    z=w[3:4+d]
    if d==6:
        # 7 physical gaps here
        C[0]=H-sum(z)
        C.append(p*p+8*h*h/3+4*(z[0]**2+z[0]*z[-1]+z[-1]**2)-(96+0*h)/5)
    if d==7:
        C.extend([z[0]-z[-1],z[-1]-z[0]])
    return C
