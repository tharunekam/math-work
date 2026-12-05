"""Read the two pinned green archives with byte, compiler, result and module checks."""
from hashlib import sha256
import json
from zipfile import ZipFile

ARCHIVES = {
    "field.zip": (15933543257, "0e843109d814bf0cd68512c6e25cba9d79388a9fc7f3282001fab33c5d255de6",
                  "c6f65c3d14802f1aa67f7afab17727c58bfe62c5", "results/verification.json", "degree22-modules"),
    "base.zip": (15932429566, "936f63327f6dfb781a1d57c6336f900d489f3d5430282619e37dad5be96dae35",
                 "07cc3bbb1d9a20ce8256f02650fb0645299b72ba", "results/result.json", "compiled-sources"),
}

def sha(data):
    return sha256(data).hexdigest()

def unpack(directory, runtime_version):
    objects = {}
    for filename, (artifact, digest, commit, manifest, prefix) in ARCHIVES.items():
        file = directory / filename
        if sha(file.read_bytes()) != digest:
            raise ValueError(f"archive hash: {filename}")
        with ZipFile(file) as archive:
            result = json.loads(archive.read(manifest))
            if result['commit'] != commit or result['version'] != runtime_version:
                raise ValueError(f"compiler or revision mismatch for {filename}")
            for rec in result['modules']:
                if rec['exit_code'] != 0 or not rec['accepted']:
                    raise ValueError(f"unaccepted module {rec}")
                module = rec['module']
                if filename == "field.zip":
                    path = 'OMAStatements/S_oeis_a401119' if module == 'S_oeis_a401119' else module
                    record_source = rec['source']
                    if sha(archive.read(f'{prefix}/{path}.lean')) != record_source:
                        raise ValueError(f"source hash: {path}")
                else:
                    path = module.removesuffix('.lean')
                    record_source = rec['sha256']
                name = path.replace('/', '.')
                archived = archive.read(f'{prefix}/{path}.olean')
                dest = directory / "objects" / (path + ".olean")
                dest.parent.mkdir(parents=True, exist_ok=True)
                if dest.exists() and sha(dest.read_bytes()) != sha(archived):
                    raise ValueError(f"inconsistent shared object: {path}")
                dest.write_bytes(archived)
                objects[name] = dict(source=record_source, object=sha(archived), path=dest, artifact=artifact)
    return objects
