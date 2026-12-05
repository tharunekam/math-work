"""Reuse the outer ordered-pair routing list as the source for each exact input coordinate."""
import re
def deduplicate(s):
 route=re.search(r'^def routes : Array Nat := #\[(.*)\]$',s,re.M)
 items=[int(w,0) for w in route[1].split(',')]
 starts=[(word%2048,node) for node,word in enumerate(items) if word]
 assert starts==sorted(starts) and starts[0][0]==0 and len(starts)<=256
 # Each 24-index block starts at a route entry, then advances within that small block.
 # Route indices are strictly increasing and the table ends with a sentinel.
 block=[max(j for j,(start,node) in enumerate(starts) if start<=24*b) for b in range(80)]
 def arr(xs):return '#['+','.join(map(str,xs))+']'
 alt='def bounds : Array Nat := '+arr([512*start+node for start,node in starts]+[512*1899])+'\n'
 alt+='def indices : Array Nat := '+arr(block)+'\n'
 s=s.replace(route[0],'def routes := W40ExactData.routes')
 s=re.sub(r'^def pairKeys : Array Nat := .*$',lambda _:route[0]+'\n'+alt,s,flags=re.M)
 old=re.search('^def key \\(i : Nat\\) := .*$',s,re.M)[0]
 new='''def locate : Nat → Nat → Nat → Nat
  | 0,_,j => j
  | fuel+1,i,j =>
    if ((bounds[j+1]?).getD 972288)/512 ≤ i then locate fuel i (j+1) else j
def key (i : Nat) :=
  let j := locate 24 i ((indices[i/24]?).getD 0)
  let b := (bounds[j]?).getD 0
  let n := b%512
  n+512*((((routes[n]?).getD 0) >>> (11+9*(i-b/512)))%512)'''
 s=s.replace(old,new)
 s=re.sub(r'^(private def (?:records|chains|symbols|subtrees|tapes)\d+) : Array Nat :=',r'\1 :=',s,flags=re.M)
 return s
