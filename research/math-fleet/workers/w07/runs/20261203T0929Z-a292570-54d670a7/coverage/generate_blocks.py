from pathlib import Path
root=Path(__file__).resolve().parent
s=['namespace A292570', '',
   'private theorem atPrefix {i : Fin 1000} (v : ℕ) (h : i.val = v)',
   '    (closed : prefixBlock actualMasks v = true) : prefixBlock actualMasks i = true :=',
   '  by simpa only [h] using closed', '',
   'set_option maxRecDepth 50000 in','set_option maxHeartbeats 0 in',
   'theorem actualCovers : Covers actualMasks := by',
   '  apply prefixBlocks_sound','  intro i']
def tree(lo,hi,indent,lead):
    if hi==lo+1:
        s.append(' '*indent+lead+f'exact atPrefix {lo} (by omega) (by decide +kernel)')
        return
    mid=(lo+hi)//2
    s.append(' '*indent+lead+f'by_cases h{mid} : i.val < {mid}')
    tree(lo,mid,indent+2,'· ')
    tree(mid,hi,indent+2,'· ')
tree(0,1000,2,'')
s+=['','end A292570']
(root/'Blocks.part').write_text('\n'.join(s)+'\n')
