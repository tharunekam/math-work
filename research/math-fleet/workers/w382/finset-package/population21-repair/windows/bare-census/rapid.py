from pathlib import Path
import re,subprocess,sys
origin=Path(sys.argv[1]).read_text()
old="""    U64 blocked=0;
    // The pivot order is increasing, so each newly forbidden site lies ahead of the pivot.
    for(int d=1;j+d<90 && 2*d<=j;d++)
        if((known&(one<<(j-d))) && (known&(one<<(j-2*d))))blocked|=1ULL<<(bit+d);"""
new="""    // P[k] records the occupied site j-1-k, padded with zeros on the left.
    // A branch at j prohibits j+d exactly when P[d-1] and P[2*d-1] both hold.
    U64 history=(j>=64) ? U64(known>>(j-64)) : (U64(known)<<(64-j));
    history=((history>>1)&0x5555555555555555ULL)|((history&0x5555555555555555ULL)<<1);
    history=((history>>2)&0x3333333333333333ULL)|((history&0x3333333333333333ULL)<<2);
    history=((history>>4)&0x0f0f0f0f0f0f0f0fULL)|((history&0x0f0f0f0f0f0f0f0fULL)<<4);
    history=__builtin_bswap64(history);
    U64 blocked=(history & compact(history>>1))<<(bit+1);"""
assert origin.count(old)==1
Path(sys.argv[2]).write_text(origin.replace(old,new))
