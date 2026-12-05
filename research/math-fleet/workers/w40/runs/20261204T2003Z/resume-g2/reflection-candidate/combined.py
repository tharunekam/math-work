"""Generate the direct-chain, signed-mask, per-computation kernel scheduling variant of the official source."""
from pathlib import Path
from argparse import ArgumentParser
import json,re
from assemble import pack,strip,NS
from fast_root import build as fast_root

def main():
    p=ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('fast',type=Path);p.add_argument('batch',type=Path);p.add_argument('units',type=Path);p.add_argument('output',type=Path);p.add_argument('--cutoff',type=int,default=105);p.add_argument('--common',action='store_true')
    a=p.parse_args();s=a.source.read_text()
    rows=[x.split() for x in a.units.read_text().splitlines()];cache={};pos=[]
    for y in rows:
        if y[2]=='closed' and len(y)-3<=a.cutoff:pos.append(cache.setdefault(tuple(map(int,y[3:])),len(cache)))
        else:pos.append(None)
    lo=s.index('namespace W40Filter\n');hi=s.index('end W40Filter',lo);i=0
    def sub(m):
        nonlocal i
        xs=m.group(1).split(',')
        out=[]
        for x in xs:
            assert int(x,16)%8<=4
            out.append(x if pos[i] is None else hex(8*pos[i]+7));i+=1
        return '['+','.join(out)+']'
    data=re.sub(r'\[(0x[0-9a-f,]+(?:x[0-9a-f,]+)*)\]',sub,s[lo:hi]);assert i==1899,i
    data+='def proofs : Array Nat := #['+','.join(hex(pack(xs,16)) for xs in cache)+']\n'
    s=s[:lo]+data+s[hi:]
    pos0=s.index('def single (i : Nat)');pos1=s.index('def block (j : Nat)',pos0)
    oldsingle=s[pos0:pos1].replace('def single','def rawSearch',1)
    new='''def shortSteps (i : Nat) := unpack 16 ((W40Filter.proofs[filterWord i / 8]?).getD 1)
def single (i : Nat) : Bool :=
  if filterWord i % 8 = 7 then
    W40PairMask.checked (cube (left (record i))) (cube (right (record i))) (shortSteps i)
  else rawSearch i
'''
    s=s[:pos0]+oldsingle+new+s[pos1:]
    frm=s.index('theorem pair_target');end=s.index('end W40FullPairs',frm)
    src=s[frm:end];src=src.replace('theorem pair_target','theorem fromSearch').replace('(passes : Passed)','(ok : rawSearch i = true)').replace('  have ok := checked low passes\n','').replace('  unfold single at ok','  unfold rawSearch at ok')
    actual=s[frm:s.index('  have ok := checked',frm)]+'''  have checkedPair := checked low passes
  by_cases direct : filterWord i % 8 = 7
  · have ok : W40PairMask.checked (cube (left (record i))) (cube (right (record i))) (shortSteps i) = true := by
      simpa only [single,if_pos direct] using checkedPair
    intro packet h67 h78 h5 h8
    exact W40PairMask.outcome ok h packet (fixedUnits_hold h67 h78 h5 h8) hp hq
  · apply fromSearch low _ hp hq
    simpa only [single,if_neg direct] using checkedPair

'''
    s=s[:frm]+src+actual+s[end:]
    # The numeric-search checker uses only the shared State, Plan, scan and rounds here.
    lo=s.index('def encodeRow ');hi=s.index('structure State',lo);s=s[:lo]+s[hi:]
    lo=s.index('def infer ',s.index('namespace W40ProgramSearch'));hi=s.index('end W40ProgramSearch',lo);s=s[:lo]+s[hi:]
    if a.common:
        s=s[:s.index('namespace W40FullCover')]
    else:
        s=fast_root(s,a.fast.read_text(),'physical')
        i=s.index('set_option maxRecDepth 100000 in\n',s.index('theorem W40FullCover.exactTarget'))
        s=s[:i]+strip(a.batch.read_text())+s[i:]
        i=s.index('set_option maxRecDepth 100000 in\n',s.index('theorem W40FullCover.exactTarget'))
        j=s.index('namespace W40FullPairs\nprivate theorem cons_yes',i)
        old=s[i:j].replace('theorem W40FullPairs.pass','theorem pass').replace('W40FullPairs.block','block').replace(':= by decide +kernel',':= by apply combine24 <;> decide +kernel')
        s=s[:i]+'namespace W40FullPairs\n'+old+'end W40FullPairs\n'+s[j:]
    # Only the target symmetry, dropped path and classification lemmas are used by this cover.
    lo=s.index('def separated ');hi=s.index('def Target ',lo);s=s[:lo]+s[hi:]
    lo=s.index('def Conditions ');hi=s.index('end W40Reflection',lo);s=s[:lo]+s[hi:]
    lo=s.index('def reasons ');hi=s.index('end W40PairData',lo);s=s[:lo]+s[hi:]
    # The shorter numeral spelling preserves the identical Nat and saves space in the tables.
    s=re.sub(r'\b0x[0-9a-f]{1,3}\b',lambda m:min((m[0],str(int(m[0],16))),key=len),s)
    s=s.replace('(cons_yes W40FullPairs.pass','(cons_yes pass')
    a.output.write_text(s);print(len(s.encode()),sum(x is not None for x in pos),len(cache))
if __name__=='__main__':main()
