"""Strip distances five, six plus one, and seven with one boundary."""
from verify import check,F,combinations_with_replacement,Path,json
from sixmore import constraints as adjacent
from higher import constraints as bypass
def run(d,A):
    todo=set(combinations_with_replacement(range(1,10),2))
    records=json.loads(Path(__file__).with_name('six.json' if d==6 else f't{d}.json').read_text())
    if d==7:
        todo.remove((6,6))
        todo.update((6,6,i) for i in range(1,5))
        records=[r for r in records if r[0]!=[6,6]]
        records.extend(json.loads(Path(__file__).with_name('h7.json').read_text()))
    vals=[]
    for t,x,y in records:
        todo.remove(tuple(t))
        if d==6:v=check(d,t,x,y,A,adjacent)
        elif len(t)==3:v=check(d,t,x,y,A,bypass,6)
        else:v=check(d,t,x,y,A)
        vals.append(v)
    assert not todo
    v=max(vals)
    print(d,len(vals),'maximum upper x 10^8',int(v*10**8)+1,'strict',v**2<F(1024,125),flush=True)
    assert v*v<F(1024,125)
if __name__=='__main__':
    for d in range(5,8):run(d,F(435,100))
