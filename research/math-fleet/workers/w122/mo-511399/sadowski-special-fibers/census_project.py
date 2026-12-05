"""Complete generalized-Pell searches up to the rigorously derived bounds."""
from pathlib import Path
import argparse, gzip, json, os, time
import fast_project
import w10_follow

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("inputs",type=Path)
    parser.add_argument("lattices",type=Path)
    parser.add_argument("destination",type=Path)
    parser.add_argument("start",type=int)
    parser.add_argument("end",type=int)
    args=parser.parse_args()
    args.destination.mkdir(exist_ok=True,parents=True)
    w10_follow.records=fast_project.fast_records
    models=json.loads(args.inputs.read_text())
    for index in range(args.start,args.end):
        abc=models[index]["abc"]
        name="-".join(map(str,abc))+".json.gz"
        cert=args.lattices/name
        destination=args.destination/name
        if destination.exists():
            continue
        while not cert.exists():
            time.sleep(1)
        lattice=json.loads(gzip.decompress(cert.read_bytes()))
        assert lattice["abc"]==abc
        exponent=lattice["originalInputExponent"]
        result=w10_follow.search(abc,10**exponent,10**8)
        assert result["status"]=="completed",result
        result["boundExponent"]=exponent
        del result["bound"]
        tmp=destination.with_suffix(".tmp")
        tmp.write_bytes(gzip.compress(json.dumps(result,separators=(",",":")).encode(),mtime=0))
        os.replace(tmp,destination)
        if index<2 or len(result["marks"])>=5 or index%25==0:
            print(index,abc,exponent,result["marks"],flush=True)

if __name__ == "__main__":
    main()
