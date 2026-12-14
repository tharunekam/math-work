#!/usr/bin/env python3
"""Measure original D2 final ZIP expansion from bounded ranges; no acceptance verdict."""
import hashlib
import json
import stat
import struct
import urllib.request
from pathlib import PurePosixPath

URL = "https://raw.githubusercontent.com/tharunekam/math-work/4cc6987098a87798c8092a539febecbe2004302e/verification/erdos128/session-46fb/shards/full-d2/receipts/49250059132-1/e12846fulld2-final-receipt-49250059132-1.zip"
SIZE = 33865440

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        raise RuntimeError("Unexpected raw URL redirect")

def read_range(start, end):
    need(0 <= start <= end < SIZE and end - start + 1 <= 4 * 1024 * 1024, "Range bound")
    request = urllib.request.Request(URL, headers={
        "Range": "bytes=" + str(start) + "-" + str(end),
        "Accept-Encoding": "identity", "User-Agent": "E128D2FinalCapacity941d"})
    with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
        need(response.status == 206, "Server ignored Range; body was not buffered")
        need(response.geturl() == URL, "Raw URL changed")
        expected = "bytes " + str(start) + "-" + str(end) + "/" + str(SIZE)
        need(response.headers.get("Content-Range") == expected, "Content-Range differs")
        data = response.read(end - start + 2)
        need(len(data) == end - start + 1, "Range response length differs")
        return data

def main():
    tail_start = max(0, SIZE - 65557)
    tail = read_range(tail_start, SIZE - 1)
    position = tail.rfind(b"PK\x05\x06")
    need(position >= 0 and len(tail) - position >= 22, "EOCD absent")
    sig, disk, cd_disk, disk_count, count, cd_bytes, cd_offset, comment = struct.unpack_from("<4s4H2IH", tail, position)
    need(position + 22 + comment == len(tail), "EOCD/comment boundary differs")
    need(disk == cd_disk == 0 and disk_count == count and count < 65535,
         "Multidisk or ZIP64 inventory requires separate review")
    need(0 < cd_bytes <= 4 * 1024 * 1024 and cd_offset + cd_bytes <= tail_start + position,
         "Central-directory bound")
    central = read_range(cd_offset, cd_offset + cd_bytes - 1)
    entries, names, parents, folders = [], set(), set(), {}
    at = 0
    while at < len(central):
        need(at + 46 <= len(central), "Truncated central entry")
        f = struct.unpack_from("<4s6H3I5H2I", central, at)
        need(f[0] == b"PK\x01\x02", "Central signature")
        n, extra, comment = f[10:13]
        end = at + 46 + n + extra + comment
        need(end <= len(central), "Central entry bound")
        name = central[at + 46:at + 46 + n].decode("utf-8" if f[3] & 0x800 else "cp437")
        need(name and name not in names and "\\" not in name and ":" not in name and "\x00" not in name,
             "Duplicate or invalid member name")
        names.add(name)
        canonical = name[:-1] if name.endswith("/") else name
        p = PurePosixPath(canonical)
        need(not p.is_absolute() and all(x not in ("", ".", "..") for x in canonical.split("/")),
             "Escaping member")
        mode = f[15] >> 16
        kind = stat.S_IFMT(mode)
        need(kind in (0, stat.S_IFREG, stat.S_IFDIR), "Nonordinary member")
        need(not f[3] & 1 and f[13] == 0 and f[8] != 0xffffffff and f[9] != 0xffffffff,
             "Encrypted, multidisk or ZIP64 member requires separate review")
        directory = name.endswith("/")
        size = f[9]
        need(not directory or size == 0, "Nonempty directory")
        for parent in p.parents:
            if parent.as_posix() != ".":
                parents.add(parent.as_posix())
        if directory:
            parents.add(canonical)
        else:
            bucket = p.parts[0]
            folders[bucket] = folders.get(bucket, 0) + size
        entries.append({"path": name, "bytes": size, "compressed_bytes": f[8],
                        "directory": directory, "compression": f[4]})
        at = end
    need(at == len(central) and len(entries) == count, "Central count differs")
    files = [e for e in entries if not e["directory"]]
    allocated = sum(((e["bytes"] + 4095) // 4096) * 4096 for e in files) + len(parents) * 4096
    print(json.dumps({
        "status": "MEASURED_CENTRAL_DIRECTORY_ONLY",
        "acceptance": False, "full_zip_digest_authenticated": False,
        "url": URL, "zip_bytes": SIZE,
        "range_bytes_read": len(tail) + len(central),
        "central_directory": {"offset": cd_offset, "bytes": cd_bytes,
                              "sha256": hashlib.sha256(central).hexdigest()},
        "members": count, "files": len(files), "directories_including_parents": len(parents),
        "expanded_file_bytes": sum(e["bytes"] for e in files),
        "estimated_4k_allocated_bytes": allocated,
        "maximum_member_bytes": max(e["bytes"] for e in files),
        "folder_expanded_bytes": folders,
        "largest_members": sorted(files, key=lambda e: e["bytes"], reverse=True)[:20],
        "zip_bytes_stored": 0, "members_extracted": 0,
        "note": "Capacity estimate only. Every ZIP byte and member must be authenticated by the separate final receipt reader."
    }, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
