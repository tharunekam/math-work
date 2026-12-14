#!/usr/bin/env python3
"""Build a UTF-8 Git transport envelope without newline conversion.

Every packet leaf must match its raw-byte manifest before serialization.
The serialized envelope is decoded again and checked against the same bytes.
No native checker, proof source, or remote repository is modified here.
"""
import argparse
import hashlib
import json
from pathlib import Path


def identity(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    packet = Path(args.packet).resolve()
    output = Path(args.output).resolve()
    if output.is_relative_to(packet):
        raise RuntimeError('Transport envelope must stay outside the immutable packet')
    paths = sorted(p for p in packet.rglob('*') if p.is_file())
    if any(p.is_symlink() for p in packet.rglob('*')):
        raise RuntimeError('Packet must not contain symlinks')
    raw = {p.relative_to(packet).as_posix(): p.read_bytes() for p in paths}
    manifest = json.loads(raw['manifest.json'].decode('utf-8'))
    if set(raw) != set(manifest['files']) | {'manifest.json'}:
        raise RuntimeError('Packet member set differs from manifest')
    for name, binding in manifest['files'].items():
        if identity(raw[name]) != binding:
            raise RuntimeError('Raw packet bytes differ from manifest: ' + name)
    # read_bytes().decode preserves CR, CRLF, LF, and terminal newlines exactly.
    contents = {name: data.decode('utf-8') for name, data in raw.items()}
    encoded = json.dumps(contents, ensure_ascii=True).encode('utf-8')
    decoded = json.loads(encoded)
    if set(decoded) != set(raw) or any(decoded[name].encode('utf-8') != data for name, data in raw.items()):
        raise RuntimeError('Serialized envelope changed packet bytes')
    output.write_bytes(encoded)
    print(json.dumps({'status': 'BYTE_EXACT_ENVELOPE_PASS', 'packet_files': len(raw),
                      'packet_bytes': sum(map(len, raw.values())), 'manifest': identity(raw['manifest.json']),
                      'envelope': identity(encoded), 'carriage_return_files': {
                          name: data.count(b'\r') for name, data in raw.items() if b'\r' in data},
                      'lean_commands_executed': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
