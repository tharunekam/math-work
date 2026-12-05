import re
def reslice(source,stride):
 a=source.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice')
 b=source.index('theorem unsat (p',a)
 bounds=re.findall(r'def slice\d+ : PLift \(Slice (\d+) (\d+)\)',source[a:b]);lo=int(bounds[0][0]);hi=int(bounds[-1][1])
 parts=[];nodes=[]
 for n in range(lo,hi,stride):
  e=min(n+stride,hi)
  parts.append(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice{n} : PLift (Slice {n} {e}) := ⟨sliceOfCheck (n := {e-n}) (by decide +kernel)⟩\n')
  nodes.append(f'slice{n}.down')
 while len(nodes)>1:
  nodes=[f'(joinSlices {nodes[i]} {nodes[i+1]})' if i+1<len(nodes) else nodes[i] for i in range(0,len(nodes),2)]
 e=source.index(' i lo (by omega))',b)
 h=source.index('(fun i lo hi => ',b)+len('(fun i lo hi => ')
 return source[:a]+''.join(parts)+source[b:h]+nodes[0]+source[e:]


def source_groups(s,group,b):
    a=s.index('def source0 :');a=s.rindex('set_option maxRecDepth',0,a);z=s.index('theorem finiteOutcome',a)
    bounds=range(0,b,group)
    defs=''.join(f'set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef source{i} : PLift (SourceSlice {i} {min(i+group,b)}) := ⟨sourceChecked (n := {min(group,b-i)}) (by decide +kernel)⟩\n' for i in bounds)
    s=s[:a]+defs+s[z:];left=s.index('((sourceJoin',s.index('exact fun i hi => sourceSound',a))
    right=s.index(' i (Nat.zero_le i) hi)',left)
    nodes=[f'source{i}.down' for i in bounds]
    while len(nodes)>1:nodes=[f'(sourceJoin {nodes[k]} {nodes[k+1]})' if k+1<len(nodes) else nodes[k] for k in range(0,len(nodes),2)]
    return s[:left]+'('+nodes[0]+s[right:]

