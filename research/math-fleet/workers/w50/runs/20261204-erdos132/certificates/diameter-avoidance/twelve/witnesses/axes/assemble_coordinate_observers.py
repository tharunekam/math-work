"""Replace just the physical observer proof while preserving its original public declarations."""
import argparse
import hashlib
from pathlib import Path


def assemble(source, output):
    data = source.read_bytes()
    blob = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert blob == "824b69bd9f5c52821a4532972dbe1864c54f2c18"
    text = data.decode("utf-8")
    theorem = text.index("theorem reject_observer ")
    start = text.index(" : False := by\n",theorem)
    end = text.index("theorem hex_unit_partner",start)
    text = text[:start] + (" : False :=\n"
        "  CoordinateProjection.reject_observer_by_coordinates c ctx table z h hi lo used many measured\n\n") + text[end:]
    text = text.replace("import CappedObserverInputs\nimport CappedRealStar\n","import CappedCoordinateObserverBridge\n",1)
    assert text.count("theorem ") == data.count(b"theorem ")
    output.write_bytes(text.encode("utf-8"))


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("source",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    assemble(args.source,args.output)
