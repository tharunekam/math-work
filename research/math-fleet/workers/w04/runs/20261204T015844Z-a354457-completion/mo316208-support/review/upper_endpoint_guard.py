"""Check the necessary whole-root source/sink separation inside a complete upper cap."""
import argparse,hashlib,json
from pathlib import Path
from paired_audit import context,acyclic
from reconstruct_general import verified_cap

def already_closed_source_path(cap,source,sink,tail):
    graph=tail+cap
    assert acyclic(graph)
    # All high cap endpoints, and the virtual sink -> source connector, are below
    # 187. Any finite augmented cycle therefore occurs inside the same 482
    # cutoff proved for the unmodified graph: beyond it a pure-tail residue
    # can be followed above the periodic threshold forever in one direction.
    virtual=graph+[(sink,source)]
    if acyclic(virtual):return None
    nxt=dict(graph);word=[source]
    while word[-1]!=sink:
        assert word[-1] in nxt and len(word)<=len(nxt);word.append(nxt[word[-1]])
    return word

def main():
    p=argparse.ArgumentParser();p.add_argument('candidate',type=Path);a=p.parse_args();raw=a.candidate.read_bytes();r=json.loads(raw)
    C=r['C'];src=r['source'];snk=r['sink'];cap=list(map(tuple,r['edges']));assert C==181 and verified_cap(C,cap,src,snk)
    word=already_closed_source_path(cap,src,snk,context()[1])
    print(json.dumps({'candidate_sha256':hashlib.sha256(raw).hexdigest(),'ordinary_complete_upper_cap':True,'source':src,'sink':snk,
        'source_reaches_sink_before_lower_assembly':word is not None,'isolated_endpoint_path_if_any':word,
        'passes_necessary_endpoint_compatibility':word is None,'proves_hamiltonian_base':False},indent=2))
if __name__=='__main__':main()
