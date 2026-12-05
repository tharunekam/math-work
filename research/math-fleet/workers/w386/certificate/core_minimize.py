"""Minimize independently replayed six-sign LRAT cores, retaining the original geometric clause IDs."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from gzip import GzipFile
from io import BytesIO
from hashlib import sha256
from pathlib import Path
import json
import os
import random
import subprocess

from central_search import HERE, SPLIT, formula, solver
from certify import replay


def search(rows, count, premises, seed, limit):
    rule_ids = list(premises)
    rng = random.Random(seed)
    if seed % 3:
        rng.shuffle(rule_ids)
    variables = list(range(count + 1))
    if seed % 4:
        order = variables[1:]
        rng.shuffle(order)
        variables[1:] = order
    inverse = {x: i for i, x in enumerate(variables)}

    def relabel(lit, table):
        return table[abs(lit)] if lit > 0 else -table[-lit]

    def rule(index):
        return rule_ids[index-1] if index <= len(rule_ids) else len(rows) + index - len(rule_ids)

    def feed(pipe):
        with pipe:
            pipe.write(f'p cnf {count} {len(rule_ids)}\n'.encode())
            for i in rule_ids:
                pipe.write((' '.join(str(relabel(z, variables)) for z in rows[i-1][1])+' 0\n').encode())

    cmd = [solver(), '--quiet', '--plain', '--stabilizeonly', '--no-chrono',
           '--lrat', '--no-binary', '-t', str(limit), '-', '-']
    db = {i: rows[i-1][1] for i in premises}
    proofs = {}
    final = None
    last = len(rows)
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        with ThreadPoolExecutor(1) as pool:
            writer = pool.submit(feed, proc.stdin)
            for line in proc.stdout:
                tokens = line.split()
                if len(tokens) < 3 or not tokens[0].isdigit() or tokens[1] == b'd':
                    continue
                ns = list(map(int,tokens))
                z = ns.index(0,1)
                idx = rule(ns[0])
                claim = tuple(relabel(x,inverse) for x in ns[1:z])
                hints = tuple(rule(j) for j in ns[z+1:-1])
                if idx <= last or ns[-1] or any(j<=0 or j>=idx for j in hints):
                    raise ValueError(('malformed RUP record', idx))
                proofs[idx] = replay(claim,hints,db)
                db[idx] = claim
                last = idx
                if not claim:
                    final = idx
            writer.result()
        code = proc.wait()
        if code != 20 or final is None:
            if code not in (0,20):
                raise RuntimeError((code, proc.stderr.read()[:180]))
            return None
    needed = set()
    todo = [final]
    while todo:
        idx = todo.pop()
        if idx not in needed:
            needed.add(idx)
            todo.extend(proofs.get(idx,()))
    core = sorted(i for i in needed if i<=len(rows))
    steps = [(i,db[i],proofs[i]) for i in sorted(needed) if i>len(rows)]
    return core, steps, len(proofs)


def evaluate(core, steps):
    lits = sum(len(c) for _,c,_ in steps)
    hints = sum(len(h) for _,_,h in steps)
    return dict(inputs=len(core), retained=len(steps), literals=lits, hints=hints,
                score=4*len(core)+2*lits+hints)


def encode_trace(steps):
    buffer = BytesIO()
    digest = sha256()
    with GzipFile(fileobj=buffer,mode='wb',mtime=0,filename='') as gz:
        for idx,cl,h in steps:
            b=(' '.join(map(str,(idx,*cl,0,*h,0)))+'\n').encode()
            digest.update(b)
            gz.write(b)
    buf = buffer.getvalue()
    return buf, dict(raw_sha256=digest.hexdigest(), gzip_bytes=len(buf),
                     gzip_sha256=sha256(buf).hexdigest())


def main(case, rounds):
    units, variables, rows, data = formula(SPLIT,case)
    path = HERE/f'H{case}-core.lrat.gz'
    report_path = HERE/f'H{case}-core.json'
    current = list(range(1,len(rows)+1))
    best_score = float('inf')
    report = dict(case=case, source_blob=SPLIT, cnf_sha256=sha256(data).hexdigest(),
                  units=units, trials=[])
    best_bytes = None
    for seed in range(rounds):
        answer = search(rows,len(variables),current,seed,60 if seed==0 else 30)
        if answer is None:
            trial = dict(seed=seed, timeout=True, selected=len(current))
        else:
            core, steps, replayed = answer
            trial = dict(seed=seed, selected=len(current), all_replayed=replayed,
                         **evaluate(core, steps))
            if trial['score'] < best_score:
                best_score = trial['score']
                best_bytes, file_info = encode_trace(steps)
                report['best'] = dict(trial,**file_info)
            if len(core) < len(current):
                current=core
        report['trials'].append(trial)
        temp=report_path.with_suffix('.tmp')
        temp.write_text(json.dumps(report,indent=2)+'\n')
        os.replace(temp,report_path)
        print(f'H{case} {trial}',flush=True)
    if best_bytes is None:
        raise RuntimeError('no refutation found')
    temp = path.with_suffix('.tmp')
    temp.write_bytes(best_bytes)
    assert sha256(temp.read_bytes()).hexdigest()==report['best']['gzip_sha256']
    os.replace(temp,path)


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('case',type=int,choices=(1,2,3))
    p.add_argument('--rounds',type=int,default=18)
    a=p.parse_args()
    main(a.case,a.rounds)
