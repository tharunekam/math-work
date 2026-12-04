"""Build both geometric lower-strip enumerators and compare all indexed outputs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time


def flip(mask):
    return sum(((mask >> (33*r+c)) & 1) << (33*r+32-c) for r in range(2) for c in range(33))


def replay(upper_path, output):
    upper_bytes = upper_path.read_bytes()
    assert sha256(upper_bytes).hexdigest() == '248f9b8636ce1491ce58a770f56343d878ad9ec29382e0187dfeccb6ff43087b'
    upper = json.loads(upper_bytes)
    masks = sorted(flip(int(m,16)) if c['flip_to_archive'] else int(m,16)
                   for c in upper['direct'] for m in c['masks'])
    assert len(masks) == len(set(masks)) == 299
    lines = [''.join(str(((s>>i)&1) + 2*((s>>(33+i))&1)) for i in range(33)) for s in masks]
    src = Path(__file__).resolve().with_name('lower.cpp')
    output.mkdir(parents=True,exist_ok=False)
    version = subprocess.check_output(['g++','--version'],text=True).splitlines()[0]

    def run(group_check):
        name = 'whole-groups' if group_check else 'pivot'
        binary = output/name
        command = ['g++','-std=c++20','-O3',str(src),'-o',str(binary)]
        if group_check:
            command.insert(3,'-DWHOLE_GROUP_CROSSCHECK')
        subprocess.run(command,check=True)
        controls = subprocess.run([str(binary),'--controls'],capture_output=True,text=True,check=True)
        ino = '299\n'+'\n'.join(lines)+'\n'
        start = time.monotonic()
        out = subprocess.run([str(binary)],input=ino,capture_output=True,text=True,check=True)
        return out.stdout, {'algorithm':name,'elapsed_seconds':round(time.monotonic()-start,2),
                 'controls':controls.stderr.strip(),'summary':out.stderr.strip(),'exit_code':out.returncode}

    with ThreadPoolExecutor(max_workers=2) as pool:
        (first,r1),(second,r2) = list(pool.map(run,[False,True]))
    assert first == second
    values = []
    for i, line in enumerate(first.splitlines()):
        fields = line.split()
        assert int(fields[0])==i and len(fields)==8 and int(fields[7])==0
        values.append({'id':i,'mask':f'{masks[i]:017x}','stage':fields[1],
            'left_bound':int(fields[2]),'right_bound':int(fields[3]),
            'left_states':int(fields[4]),'right_states':int(fields[5]),
            'eligible_pairs':int(fields[6]),'compatible_pairs':int(fields[7])})
    assert len(values)==299
    counts={label:sum(v['stage']==label for v in values) for label in ('first','extraA','extraB','join')}
    assert counts=={'first':245,'extraA':2,'extraB':32,'join':20}
    assert sum(v['eligible_pairs'] for v in values)==5883806
    data=json.dumps(values,separators=(',',':'))+'\n'
    (output/'branches.json').write_text(data)
    receipt={'compiler':version,'source_sha256':sha256(src.read_bytes()).hexdigest(),
        'input_sha256':sha256(upper_bytes).hexdigest(),'branches_sha256':sha256(data.encode()).hexdigest(),
        'outcomes':counts,'algorithms':[r1,r2],'eligible_pairs':5883806,'compatible_pairs':0}
    (output/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('upper_result',type=Path)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    replay(args.upper_result,args.output.resolve())
