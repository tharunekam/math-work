#!/usr/bin/env python3
"""Retrieve the pinned six-site certificates and replay their integer identities."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
import multiprocessing
import os
from pathlib import Path
import platform
import subprocess
import sys
import time
import urllib.request

ASSET_URL = "https://github.com/alonamit1729/planar-distance-sets/releases/download/g7-certificates-v1/level6.jsonl.gz"
ASSET_SHA256 = "64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab"
ASSET_BYTES = 218416546
EXPECTED_COUNT = 517001
EXPECTED_DEGREES = {3: 380254, 4: 135749, 5: 998}
BRANCH = "research/math-fleet/w50"


def add(left, right, scale=1):
    result = dict(left)
    for key, value in right.items():
        total = result.get(key, 0) + scale * value
        if total:
            result[key] = total
        else:
            result.pop(key, None)
    return result


def multiply(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            key = tuple(i + j for i, j in zip(a, b))
            result[key] = result.get(key, 0) + x * y
    return {key: value for key, value in result.items() if value}


def check_record(record):
    pattern = record["pattern"]
    if record["n"] != 6 or len(pattern) != 15:
        raise ValueError("Unexpected six-site record")
    colors = max(pattern) + 1
    if not 1 <= colors <= 6 or set(pattern) != set(range(colors)):
        raise ValueError("Invalid color palette")
    table = {}
    for (i, j), color in zip(itertools.combinations(range(6), 2), pattern):
        table[i, j] = table[j, i] = color

    def variable(color):
        if not isinstance(color, int) or not 0 <= color < colors:
            raise ValueError("Invalid variable")
        return {tuple(int(index == color) for index in range(colors)): 1}

    def entry(base, i, j):
        if i == j:
            return add(variable(table[base, i]), variable(table[base, i]))
        return add(add(variable(table[base, i]), variable(table[base, j])),
                   variable(table[i, j]), -1)

    def minor(base, rows, columns):
        if not isinstance(base, int) or not 0 <= base < 6:
            raise ValueError("Invalid base")
        for triple in (rows, columns):
            if len(triple) != 3 or len(set(triple)) != 3 or base in triple:
                raise ValueError("Invalid minor indices")
            if any(not isinstance(index, int) or not 0 <= index < 6 for index in triple):
                raise ValueError("Minor index outside six sites")
        matrix = [[entry(base, i, j) for j in columns] for i in rows]
        result = {}
        for permutation, sign in (
            ((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
            ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1),
        ):
            product = multiply(multiply(matrix[0][permutation[0]],
                                        matrix[1][permutation[1]]),
                               matrix[2][permutation[2]])
            result = add(result, product, sign)
        return result

    scale = record["scale"]
    if not isinstance(scale, int) or scale == 0:
        raise ValueError("Invalid scale")
    difference = {(0,) * colors: scale}
    for factor, exponent in record["product"]:
        if len(factor) not in (1, 2) or not isinstance(exponent, int) or exponent < 1:
            raise ValueError("Invalid product factor")
        if len(factor) == 2 and factor[0] == factor[1]:
            raise ValueError("Zero product factor")
        polynomial = variable(factor[0])
        if len(factor) == 2:
            polynomial = add(polynomial, variable(factor[1]), -1)
        for _ in range(exponent):
            difference = multiply(difference, polynomial)
    for base, rows, columns, multiplier in record["terms"]:
        weight = {}
        for coefficient, exponents in multiplier:
            if not isinstance(coefficient, int) or len(exponents) != colors:
                raise ValueError("Invalid multiplier")
            if any(not isinstance(exponent, int) or exponent < 0 for exponent in exponents):
                raise ValueError("Invalid multiplier exponent")
            weight = add(weight, {tuple(exponents): coefficient})
        difference = add(difference, multiply(weight, minor(base, rows, columns)), -1)
    if difference:
        raise ValueError("Polynomial identity failed for " + "".join(map(str, pattern)))
    return 1


def check_line(line):
    return check_record(json.loads(line))


def records(path):
    with gzip.open(path, "rt", encoding="utf-8") as handle:
        for line in handle:
            if line.strip():
                yield line


def download(path):
    digest = hashlib.sha256()
    size = 0
    request = urllib.request.Request(ASSET_URL, headers={"User-Agent": "W50-six-site-certificate-check"})
    with urllib.request.urlopen(request, timeout=120) as response, path.open("wb") as output:
        while chunk := response.read(1024 * 1024):
            output.write(chunk)
            digest.update(chunk)
            size += len(chunk)
    actual = digest.hexdigest()
    if size != ASSET_BYTES or actual != ASSET_SHA256:
        raise ValueError("Release artifact digest or size differs")
    return {"url": ASSET_URL, "bytes": size, "sha256": actual}


def run_git(*arguments, check=True):
    return subprocess.run(["git", *arguments], check=check, text=True, capture_output=True)


def publish(paths, message):
    run_git("config", "user.name", "W50 certificate verifier")
    run_git("config", "user.email", "w50-verifier@users.noreply.github.com")
    run_git("add", "--", *map(str, paths))
    unchanged = run_git("diff", "--cached", "--quiet", check=False)
    if unchanged.returncode == 0:
        return run_git("rev-parse", "HEAD").stdout.strip()
    run_git("commit", "-m", message)
    for attempt in range(30):
        run_git("fetch", "origin", BRANCH)
        run_git("rebase", "FETCH_HEAD")
        pushed = run_git("push", "origin", "HEAD:" + BRANCH, check=False)
        if pushed.returncode == 0:
            return run_git("rev-parse", "HEAD").stdout.strip()
        time.sleep(2)
    raise RuntimeError("Could not publish the verified checkpoint after 30 attempts")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--publish", action="store_true")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    output = base / "six-catalogue-release"
    word_directory = output / "words"
    word_directory.mkdir(parents=True, exist_ok=True)
    archive = Path(os.environ.get("RUNNER_TEMP", str(output))) / "w50-level6.jsonl.gz"
    started = time.time()
    asset = download(archive)
    manifest = {
        "schema": 1, "asset": asset, "sourceCommit": os.environ.get("GITHUB_SHA"),
        "python": sys.version, "platform": platform.platform(), "nativeLean": "pending",
    }
    seen = set()
    degrees = {}
    parts = []
    batch = []
    count = 0
    for line in records(archive):
        record = json.loads(line)
        if record["n"] != 6 or len(record["pattern"]) != 15:
            raise ValueError("Unexpected pattern shape")
        word = "".join(map(str, record["pattern"]))
        if len(word) != 15 or any(color not in "012345" for color in word) or word in seen:
            raise ValueError("Invalid or duplicate six-site word")
        seen.add(word)
        degree = sum(exponent for _, exponent in record["product"])
        degrees[degree] = degrees.get(degree, 0) + 1
        batch.append(word)
        count += 1
        if len(batch) == 4096:
            path = word_directory / f"{len(parts):03d}.txt"
            text = "\n".join(batch) + "\n"
            path.write_text(text, encoding="utf-8")
            parts.append({"path": str(path.relative_to(base)), "count": len(batch),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()})
            batch = []
    if batch:
        path = word_directory / f"{len(parts):03d}.txt"
        text = "\n".join(batch) + "\n"
        path.write_text(text, encoding="utf-8")
        parts.append({"path": str(path.relative_to(base)), "count": len(batch),
                      "sha256": hashlib.sha256(text.encode()).hexdigest()})
    if count != EXPECTED_COUNT or degrees != EXPECTED_DEGREES:
        raise ValueError("Release census differs from the pinned counts")
    manifest.update({"status": "release_digest_and_word_index_checked",
                     "records": count, "degrees": degrees, "parts": parts})
    manifest_path = output / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    if args.publish:
        manifest["wordIndexCommit"] = publish(
            [word_directory, manifest_path],
            "Erdos 132 archive pinned 517001 six-site obstruction words, root sorry 1")
    checked = 0
    with multiprocessing.Pool(args.workers) as pool:
        for result in pool.imap_unordered(check_line, records(archive), chunksize=128):
            checked += result
            if checked % 25000 == 0:
                print(json.dumps({"exactIdentitiesChecked": checked, "elapsedSeconds": time.time() - started}),
                      flush=True)
    if checked != EXPECTED_COUNT:
        raise ValueError("Incomplete exact identity replay")
    manifest.update({"status": "native_integer_identity_replay_complete",
                     "exactIdentitiesChecked": checked, "workers": args.workers,
                     "elapsedSeconds": time.time() - started, "exitStatus": 0})
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    if args.publish:
        completion = publish(
            [manifest_path],
            "Erdos 132 verify all 517001 six-site integer identities, root sorry 1")
        print(json.dumps({"completionCommit": completion}), flush=True)
    print(json.dumps(manifest, indent=2), flush=True)


if __name__ == "__main__":
    main()
