"""Validate a separating integer linear combination on every admissible column."""
def check(cert,key,columns,rhs,equalities):
    dual=cert[','.join(map(str,key))]
    if dual=='feasible':
        return True
    assert len(dual)==len(rhs)
    assert all(v>=0 for v in dual[equalities:])
    assert sum(x*y for x,y in zip(dual,rhs))<0
    for column in columns:
        assert len(column)==len(dual)
        assert sum(x*y for x,y in zip(dual,column))>=0
    return False
