"""Apply the tight seven-color and collinear negative controls to 49 labels."""
import argparse
from itertools import combinations
import subprocess


def run(binary,collinear):
    sites=[*range(16),*([0]*33)]
    def edge(i,j):
        k=(sites[i]-sites[j])%16;d=min(k,16-k)
        return d if d<=1 else d-1
    content='\n'.join(['8 1',*(f'{i} 0 0 0' for i in range(8)),f'{int(not collinear)} 0 0 0',
        ' '.join(str(edge(i,j)) for i,j in combinations(range(49),2)),
        ' '.join('0' for _ in combinations(range(49),3)),'1 1 0 0 0'])+'\n'
    result=subprocess.run([binary],input=content,text=True,capture_output=True,check=True)
    assert ('CANDIDATE' in result.stdout)==(not collinear)
    print(('all_triples_forbidden' if collinear else 'seven_color_positive'),result.stdout.strip().replace('\n',' | '))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('binary');a=p.parse_args()
    for collinear in (False,True):run(a.binary,collinear)
