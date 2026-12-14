#!/usr/bin/env python3
"""Authenticate one actual artifact with the frozen reader and sealed RAM input.

This transport wrapper changes no reader or native-proof acceptance gate.
It executes only the already reviewed local reader; archive code is never run.
"""
from pathlib import Path, PurePosixPath
import argparse
import fcntl
import hashlib
import io
import json
import os
import stat
import subprocess
import sys
import time
import urllib.parse
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parents[1]
RUN = 49270745870
JOB = 151588099051
WORKFLOW = 'dd18efa2d746c04efdf34cf3e921fd02c356181f'
SOURCE = '1f75f9a1e01aaaa0dbe494e5a2203f8e31d7cfa4'
EVIDENCE = '8fcf1a00b283c707464dedb3d04a2bd192a1f235'
ARTIFACT = 16743585023
ZIP_SIZE = 15568594
ZIP_SHA = '55a790baa725c355e9e195a71257580072383657227ce9db77d9091db78312ce'
TAR_SIZE = 7745962
TAR_SHA = 'd183cb2b47f4c2129d721d1ebf6ca1ac663470fe060a7ad1d7a8819dd28d0af2'
READER_SHA = '9961a35cfedd64bc6d3a679da295b0ba4c55fcce6e437872938dded9fe412b00'
SERIALIZER_SHA = 'a78bb4583a9746dea78570c1885500356da9bd1ecebdcb199645cf42709d890d'
TAR_SUFFIX = 'verification/erdos1052/session-026b/row764/runs/49270745870-1/row764-complete.tar.gz'
# This Python build omits the names, but the host's Linux/glibc headers define
# F_ADD_SEALS=1033, F_GET_SEALS=1034 and SEAL/SHRINK/GROW/WRITE bits 1/2/4/8.
# Checked directly in /usr/include/linux/fcntl.h and bits/fcntl-linux.h.
ADD_SEALS = getattr(fcntl, 'F_ADD_SEALS', 1033)
GET_SEALS = getattr(fcntl, 'F_GET_SEALS', 1034)
REQUIRED_SEALS = 0x0001 | 0x0002 | 0x0004 | 0x0008


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def binding(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')


def https_url(url):
    parsed = urllib.parse.urlsplit(url)
    need(parsed.scheme == 'https' and parsed.hostname and not parsed.username and not parsed.password,
         'Artifact download requires credential-free HTTPS transport')


class HTTPSRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        https_url(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--download-request', type=Path, required=True)
    parser.add_argument('--repository', type=Path, required=True)
    args = parser.parse_args()
    output = ROOT / 'runs/49270745870-1'
    reader = ROOT / 'authentication/authenticate.py'
    serializer = ROOT / 'authentication/lean-module.cpp'
    need(binding(reader.read_bytes())['sha256'] == READER_SHA, 'Frozen reader differs')
    need(binding(serializer.read_bytes())['sha256'] == SERIALIZER_SHA, 'Official serializer differs')
    need(not (output / 'authentication.json').exists(), 'Refusing to repeat/overwrite actual authentication')
    record = {'status': 'TRANSPORT_OR_AUTHENTICATION_FAILED', 'run_id': RUN, 'job_id': JOB,
              'artifact_id': ARTIFACT, 'workflow_commit': WORKFLOW, 'source_commit': SOURCE,
              'evidence_commit': EVIDENCE, 'native_execution_performed': False,
              'archived_code_executed': False, 'reader_sha256': READER_SHA,
              'wrapper': binding(Path(__file__).read_bytes())}
    fd = None
    phase = 'download'
    try:
        config = json.loads(args.download_request.read_text())
        need(config['artifact_id'] == ARTIFACT, 'Wrong materialized artifact reference')
        https_url(config['download_url'])
        opener = urllib.request.build_opener(HTTPSRedirect())
        request = urllib.request.Request(config['download_url'], headers={'Accept-Encoding': 'identity'})
        parts, digest, total = [], hashlib.sha256(), 0
        try:
            with opener.open(request, timeout=120) as response:
                https_url(response.geturl())
                need(response.status == 200, 'Artifact download HTTP status differs')
                need(response.headers.get('Content-Encoding', 'identity') == 'identity', 'Encoded download refused')
                declared = response.headers.get('Content-Length')
                if declared is not None:
                    need(declared.isdigit() and int(declared) == ZIP_SIZE, 'Artifact HTTP length differs')
                while True:
                    block = response.read(min(1024 * 1024, ZIP_SIZE + 1 - total))
                    if not block:
                        break
                    total += len(block)
                    need(total <= ZIP_SIZE, 'Artifact body exceeds exact size')
                    digest.update(block)
                    parts.append(block)
        except Exception as error:
            # Do not expose a signed download URL through HTTP exceptions.
            raise RuntimeError('HTTPS artifact transport failed: ' + type(error).__name__) from None
        need(total == ZIP_SIZE and digest.hexdigest() == ZIP_SHA, 'Actual full ZIP digest/size differs')
        raw = b''.join(parts)
        del parts
        record['outer_zip'] = {'bytes': total, 'sha256': digest.hexdigest(),
                               'materialized_download_file_id': config['file_id'],
                               'complete_body_authenticated_before_zip_parse': True}
        del config, request
        args.download_request.unlink()
        phase = 'zip_crc_and_native_archive'
        inventory, seen, native, total_expanded = [], set(), None, 0
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            infos = archive.infolist()
            need(0 < len(infos) <= 10000, 'Unexpected artifact member count')
            for info in infos:
                name = info.filename
                path = PurePosixPath(name.rstrip('/'))
                need(name and name not in seen and not path.is_absolute() and '..' not in path.parts and
                     '.' not in path.parts and '\\' not in name and '\0' not in name and
                     str(path) == name.rstrip('/'), 'Unsafe or duplicate artifact member')
                seen.add(name)
                mode = stat.S_IFMT(info.external_attr >> 16)
                need(mode in (0, stat.S_IFREG, stat.S_IFDIR), 'Artifact links/devices refused')
                need(not (info.flag_bits & 1), 'Encrypted artifact member refused')
                total_expanded += info.file_size
                need(info.file_size <= 128 * 1024 * 1024 and total_expanded <= 512 * 1024 * 1024,
                     'Artifact expansion bound exceeded')
                h, count = hashlib.sha256(), 0
                with archive.open(info) as stream:
                    while True:
                        block = stream.read(1024 * 1024)
                        if not block:
                            break
                        count += len(block)
                        h.update(block)
                need(count == info.file_size, 'Artifact member size/CRC differs')
                inventory.append({'path': name, 'bytes': count, 'sha256': h.hexdigest(),
                                  'zip_crc32': '%08x' % info.CRC})
                if name == TAR_SUFFIX or name.endswith('/' + TAR_SUFFIX):
                    need(native is None, 'More than one actual native archive')
                    native = archive.read(info)
                    record['native_member'] = name
        need(native is not None, 'Actual native archive is missing')
        need(len(native) == TAR_SIZE and hashlib.sha256(native).hexdigest() == TAR_SHA,
             'Exact committed native archive digest/size differs')
        record['native_archive'] = binding(native)
        record['outer_members'] = len(inventory)
        record['outer_expanded_bytes'] = total_expanded
        record['all_outer_member_crc_and_hashes_checked'] = True
        save(output / 'outer-artifact-inventory.json', inventory)
        fd = os.memfd_create('row764-native-49270745870', os.MFD_ALLOW_SEALING | os.MFD_CLOEXEC)
        view = memoryview(native)
        while view:
            written = os.write(fd, view)
            need(written > 0, 'Native memfd write failed')
            view = view[written:]
        os.lseek(fd, 0, os.SEEK_SET)
        seals = REQUIRED_SEALS
        fcntl.fcntl(fd, ADD_SEALS, seals)
        need(fcntl.fcntl(fd, GET_SEALS) == seals and stat.S_ISREG(os.fstat(fd).st_mode) and
             os.fstat(fd).st_size == TAR_SIZE, 'Exact sealed regular memfd could not be established')
        record['archive_input'] = {'kind': 'sealed regular memfd', 'bytes': TAR_SIZE,
                                   'sha256': TAR_SHA, 'seals': seals, 'write_grow_shrink_seal_blocked': True}
        phase = 'frozen_reader'
        argv = [sys.executable, str(reader), '--archive', '/proc/self/fd/' + str(fd),
                '--archive-sha256', TAR_SHA, '--repository', str(args.repository.resolve()),
                '--source-commit', SOURCE, '--workflow-commit', WORKFLOW, '--evidence-commit', EVIDENCE,
                '--run-id', str(RUN), '--attempt', '1', '--job-id', str(JOB),
                '--run-json', str(output / 'run.json'), '--jobs-json', str(output / 'jobs.json'),
                '--job-log', str(output / 'job.log'), '--serializer-source', str(serializer),
                '--output', str(output / 'authentication.json'), '--require-pass']
        save(output / 'authentication-command.json', {'argv': argv, 'cwd': str(output),
             'archive_input': record['archive_input'], 'reader': binding(reader.read_bytes()),
             'reproduction': 'Retrieve the byte-identical native archive from the pinned evidence commit or Actions artifact; replace only the /proc/self/fd/N input path with that ordinary file path.'})
        started = time.monotonic()
        completed = subprocess.run(argv, cwd=output, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   pass_fds=(fd,), timeout=900, check=False)
        (output / 'authentication.stdout').write_bytes(completed.stdout)
        (output / 'authentication.stderr').write_bytes(completed.stderr)
        record['reader_execution'] = {'exit_code': completed.returncode,
             'elapsed_seconds': time.monotonic() - started,
             'stdout': binding(completed.stdout), 'stderr': binding(completed.stderr)}
        need(binding(reader.read_bytes())['sha256'] == READER_SHA, 'Frozen reader changed during execution')
        report = json.loads((output / 'authentication.json').read_text())
        need(completed.returncode == 0 and report['status'] == 'AUTHENTICATED_NATIVE_PASS' and
             report['native_pass'] is True and report['root_proved'] is False and
             report['stock_checker_verdict'] is None, 'Frozen reader did not authenticate the exact native pass')
        record['authentication_report'] = binding((output / 'authentication.json').read_bytes())
        record['status'] = 'ACTUAL_OUTER_ARTIFACT_AND_NATIVE_TRANSCRIPT_AUTHENTICATED'
    except Exception as error:
        record['failure'] = {'phase': phase, 'type': type(error).__name__,
                             'message': str(error) if phase != 'download' else 'Artifact download failed; signed URL withheld'}
    finally:
        if fd is not None:
            os.close(fd)
        if args.download_request.exists():
            args.download_request.unlink()
        save(output / 'artifact-transport-and-authentication.json', record)
    print(json.dumps({'status': record['status'], 'native_execution_performed': False,
                      'receipt': str(output / 'artifact-transport-and-authentication.json'),
                      'failure': record.get('failure')}))
    return 0 if record['status'] == 'ACTUAL_OUTER_ARTIFACT_AND_NATIVE_TRANSCRIPT_AUTHENTICATED' else 1


if __name__ == '__main__':
    raise SystemExit(main())
