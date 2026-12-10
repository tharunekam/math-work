"""Verify compact checkpoint board encoding using only added chords of the fixed path.
The code is a proposed data representation, not a Lean proof.
"""
import json,sys
from pathlib import Path
from hashlib import sha256
source=Path(sys.argv[1]); plan=json.loads(source.read_text())['recommended_plan']
root=sum((1<<(22*u+u+1))|(1<<(22*(u+1)+u)) for u in range(20))
chords=[(u,v) for u in range(21) for v in range(u+2,21)];assert len(chords)==190
board_data=[]; by_board={}; index={}
for i,b in plan['board_literals'].items():
    e,m=int(b['edges'],16),int(b['marks'],16); assert e&root==root and m<2**21
    if (e,m) not in by_board:
        extras=[k for k,(u,v) in enumerate(chords) if e>>(22*u+v)&1]
        # One byte per chord, with zero terminator, then mark bits.
        encoded=m|sum((k+1)<<(21+8*j) for j,k in enumerate(extras))
        out=root; bits=encoded>>21; count=0
        while bits:
            k=(bits&255)-1; assert 0<=k<len(chords)
            u,v=chords[k];out|=(1<<(22*u+v))|(1<<(22*v+u));bits>>=8;count+=1
        assert out==e and encoded&((1<<21)-1)==m and count==len(extras)
        by_board[e,m]=len(board_data);board_data.append(encoded)
    index[i]=by_board[e,m]
# Fixed-width bit-packed pages support indexed extraction without an O(n) list walk.
width=max(x.bit_length() for x in board_data);page_size=16
pages=[sum(x<<(width*j) for j,x in enumerate(board_data[i:i+page_size])) for i in range(0,len(board_data),page_size)]
for i,c in enumerate(board_data):assert (pages[i//page_size]>>(width*(i%page_size)))&((1<<width)-1)==c
# Also compare fixed upper-triangle bitmask codes (210-bit records) and variable-length literals.
summary={'source_sha256':sha256(source.read_bytes()).hexdigest(),'boards':len(board_data),'max_chords':(width-21+7)//8,'record_bits':width,'pages':len(pages),'page_records':page_size,'paged_hex_bytes':sum(len(hex(p)) for p in pages),'variable_hex_bytes':sum(len(hex(x)) for x in board_data),'fixed_triangle_hex_bytes':len(board_data)*((190+21+3)//4),'original_board_literal_bytes':plan['literal_bytes_only'],'remaining_source_budget':plan['remaining_source_budget'],'verified_exact_roundtrip':True,'exit_status':0}
print(json.dumps(summary,indent=2)); Path(sys.argv[2]).write_text(json.dumps({'summary':summary,'node_to_board':index,'pages':[hex(p) for p in pages]},indent=2)+'\n')
