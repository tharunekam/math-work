"""Check the exact two words and all cross-distance ranks in the affine pairing."""
from pathlib import Path
def main():
    lines=(Path(__file__).parent/'six_component_rank_stream.txt').read_text().splitlines()
    assert len(lines)==3 and lines[0]=='shape 0,1,2,3,4,5, removed 63'
    assert {line.split()[1] for line in lines[1:]}=={'0000000000010','0000000000020'}
    (v,)=tuple(line.split()[3] for line in lines[1:] if line.split()[1]=='0000000000020')
    count=0
    for i in range(7):
        for j in range(7-i):
            a=11-i;b=(12+j)%13;t=(b-a)%13
            if t>6:a,t=b,13-t
            q=12*a+2*(t-1)
            assert tuple(map(int,v[q:q+2]))==(2+i+j,2+i+j)
            count+=1
    assert count==28
    print('six-component patterns 1, words 2, rank-two cross pairs certified',count)
if __name__=='__main__':main()
