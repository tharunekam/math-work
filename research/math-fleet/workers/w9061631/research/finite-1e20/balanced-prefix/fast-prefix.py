"""Use the exact existing 135-leaf list tree for branch-directed residue lookup."""
from pathlib import Path
import hashlib,json,re,sys
src,out,prefix=map(Path,sys.argv[1:4])
b=src.read_bytes()
git=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
allowed={"57ec64549092a7f45ca561e0f061eb84990d7d0f","7ae9ad9b38370646023242257eb8055c32f8fb29"}
assert git(b) in allowed
s=b.decode(); patt=r'^private def (fusedPart\d+) : List ℕ := \[([^\]]+)\]$'
leaves={n:[int(x) for x in ls.split(',')] for n,ls in re.findall(patt,s,re.M)}
decl=re.search(r'^def residues : List ℕ := ([^\n]+)$',s,re.M)
tokens=iter(re.findall(r'fusedPart\d+|\+\+|[()]',decl[1]))
def parse():
    tok=next(tokens)
    if tok!='(':
        return '.leaf '+tok,leaves[tok]
    lo,first=parse();assert next(tokens)=='++';hi,second=parse();assert next(tokens)==')'
    assert max(first)<min(second)
    return '(.branch '+str(min(second))+' ('+lo+') ('+hi+'))',first+second
tree,one=parse()
assert next(tokens,None) is None and len(one)==270 and len(set(one))==270
code="""private inductive PrefixLookup where
  | leaf (values : List ℕ)
  | branch (pivot : ℕ) (lo hi : PrefixLookup)

private def PrefixLookup.values : PrefixLookup → List ℕ
  | .leaf xs => xs
  | .branch _ lo hi => lo.values ++ hi.values

private def PrefixLookup.accepts (r : ℕ) : PrefixLookup → Bool
  | .leaf xs => decide (r ∈ xs)
  | .branch pivot lo hi => if r < pivot then lo.accepts r else hi.accepts r

private theorem PrefixLookup.accepts_sound {r : ℕ} {t : PrefixLookup}
    (hit : t.accepts r = true) : r ∈ t.values := by
  induction t with
  | leaf xs => exact of_decide_eq_true hit
  | branch pivot lo hi lhs rhs =>
    by_cases side : r<pivot
    · have good : lo.accepts r=true := by simpa only [PrefixLookup.accepts,if_pos side] using hit
      exact List.mem_append_left _ (lhs good)
    · have good : hi.accepts r=true := by simpa only [PrefixLookup.accepts,if_neg side] using hit
      exact List.mem_append_right _ (rhs good)

private def prefixLookup : PrefixLookup := TREE

private theorem prefix_lookup_mem {r : ℕ} (hit : prefixLookup.accepts r=true) : r∈residues := by
  change r ∈ prefixLookup.values
  exact PrefixLookup.accepts_sound hit

""".replace('TREE',tree)
start=s.index('set_option maxRecDepth',decl.end())
s=s[:start]+code+s[start:]
assert s.count('(fun r => decide (r ∈ residues))')==2
s=s.replace('(fun r => decide (r ∈ residues))','(fun r => prefixLookup.accepts r)')
old='    simpa only [hm] using (of_decide_eq_true hc)'
assert s.count(old)==1
s=s.replace(old,'    simpa only [hm] using (prefix_lookup_mem hc)')
out.write_text(s)
core=prefix.read_text();p=core.index('end SierpinskiBitmapRange17');core=core[:p]+code.replace('ℕ','Nat')+core[p:]
core=core.replace('walk (fun r => decide (r ∈ residues))','walk (fun r => prefixLookup.accepts r)')
core=core.replace('private def prefixLookup','def prefixLookup').replace('private inductive PrefixLookup','inductive PrefixLookup').replace('private def PrefixLookup.','def PrefixLookup.')
core=core.replace('theorem prefix_checked :','theorem prefix_checked :')
prefix.with_name('FastPrefix.lean').write_text(core)
print(json.dumps({'inputBlob':git(b),'outputBlob':git(s.encode()),'newBytes':len(s.encode()),'inputLeaves':len(leaves),'originalResidues':len(one),'fastStandaloneSHA256':hashlib.sha256(core.encode()).hexdigest()},indent=2))
