"""Case-sensitive catalogue roots and the three repository path families examined by a filing census."""
import hashlib
import json
import re

DIRECTORIES=("proofs","reductions","statements")
ID=re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,179}")
SCOPE_SCHEMA="w67-pr-path-cohort-v1"


class Cohort:
    def __init__(self,path,expected):
        raw=path.read_bytes();self.sha256=hashlib.sha256(raw).hexdigest()
        if self.sha256!=expected:raise ValueError("Cohort file SHA256 differs")
        spec=json.loads(raw)
        if set(spec)!={"schema","targets","canonical_commit"} or spec["schema"]!=SCOPE_SCHEMA:
            raise ValueError("Unexpected cohort schema")
        targets=spec["targets"]
        if (not isinstance(targets,list) or not 1<=len(targets)<=100 or
                not all(isinstance(t,str) and ID.fullmatch(t) and ".." not in t and not t.endswith(".") for t in targets)
                or len(set(targets))!=len(targets)):
            raise ValueError("Expected distinct, safe catalogue IDs")
        if not re.fullmatch("[0-9a-f]{40}",spec["canonical_commit"]) or spec["canonical_commit"]=="0"*40:
            raise ValueError("Invalid canonical commit")
        self.targets=tuple(sorted(targets));self.canonical=spec["canonical_commit"];self.baseline=None
        self.pattern=re.compile(rb"("+b"|".join(re.escape(t.encode()) for t in self.targets)+rb")\.R[1-9][0-9]*\.lean")
        self.short={t+".lean":t for t in self.targets}
        exact=b"|".join(re.escape(t.encode()) for t in self.short)
        self.probe={"proofs":re.compile(b" (?:"+exact+b")\x00"),"statements":re.compile(b" (?:"+exact+b")\x00"),
                    "reductions":re.compile(b" "+self.pattern.pattern+b"\x00")}

    def describe(self):
        return {"scope_sha256":self.sha256,"target_ids":list(self.targets),"canonical_commit":self.canonical,
                "path_rules":{"proof":"proofs/<id>.lean","direct_reduction":"reductions/<id>.R[1-9][0-9]*.lean",
                              "statement":"statements/<id>.lean"}}

    def target(self,path):
        if not isinstance(path,str):return None
        directory,sep,name=path.partition("/")
        if not sep or "/" in name:return None
        if directory in ("proofs","statements"):return self.short.get(name)
        if directory!="reductions":return None
        m=self.pattern.fullmatch(name.encode())
        return m[1].decode() if m else None

    def key(self,target):
        return "proofs/"+target+".lean"

    def criterion(self,path):
        return {"proofs":"proof","reductions":"direct_reduction","statements":"statement"}[path.split("/",1)[0]]

    def matches(self,directory,raw):
        if not self.probe[directory].search(raw):return {}
        result={};pos=0
        while pos<len(raw):
            space=raw.index(b" ",pos);zero=raw.index(b"\0",space+1)
            if zero+21>len(raw):raise ValueError("Truncated Git tree entry")
            name=raw[space+1:zero]
            if name.isascii():
                path=directory+"/"+name.decode()
                if self.target(path):
                    if path in result:raise ValueError("Repeated matching Git entry")
                    result[path]={"mode":raw[pos:space].decode(),"object":raw[zero+1:zero+21].hex()}
            pos=zero+21
        return result
