"""Generate a refutation conditioned on one orientation, for the geometric reduction."""
import prove
from encoder import TARGET,PINS,instance
from pathlib import Path
import sys
CUT=(6,8,10)
def with_cut(path,positive):
    variables,rows=instance(path)
    i=variables.index(('color',*CUT))+1
    return variables,rows+[(('unit',*CUT,positive),(i if positive else -i,))]
if __name__=='__main__':
    value=sys.argv.pop(1)
    assert value in ('H1','H2')
    positive=value=='H2'
    prove.TARGET=TARGET+'.R1.'+value
    prove.PINS=(*PINS,(*CUT,positive))
    prove.instance=lambda path:with_cut(path,positive)
    prove.main()
