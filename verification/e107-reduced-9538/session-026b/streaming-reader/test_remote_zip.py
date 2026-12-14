#!/usr/bin/env python3
"""Offline transport fault injection and genuine ZipFile integration tests."""
from collections import Counter
from email.message import Message
import hashlib
import io
import json
from pathlib import Path
import re
import tracemalloc
import urllib.error
import zipfile

from remote_zip import VerifiedRemoteFile, VerificationError

URL = "https://objects.invalid/archive.zip?signature=DO_NOT_DISCLOSE_026B"
DATA = bytes(range(256)) * 19 + b"tail!"
CASES = []


class Response:
    def __init__(self, owner, body, status, headers, final_url=URL):
        self.owner, self.body, self.status = owner, io.BytesIO(body), status
        self.headers = Message()
        for key, value in headers.items():
            if value is not None:
                self.headers[key] = value
        self.final_url, self.closed = final_url, False

    def geturl(self):
        return self.final_url

    def read(self, count):
        self.owner.read_sizes.append(count)
        if self.owner.stream_error:
            raise OSError(URL)
        if self.owner.oversized_read:
            return self.body.read(count + 1)
        return self.body.read(min(count, self.owner.short_read or count))

    def close(self):
        self.closed = True
        self.body.close()

    def __enter__(self):
        return self

    def __exit__(self, *unused):
        self.close()


class Transport:
    def __init__(self, data=DATA, *, mutation=None, short_read=13,
                 stream_error=False, oversized_read=False, opener_error=None,
                 before_full=None):
        self.data, self.mutation, self.short_read = data, mutation, short_read
        self.stream_error, self.oversized_read = stream_error, oversized_read
        self.opener_error, self.before_full = opener_error, before_full
        self.requests, self.responses, self.read_sizes = [], [], []

    def __call__(self, request, timeout):
        if self.opener_error:
            raise self.opener_error
        headers = {key.lower(): value for key, value in request.header_items()}
        assert request.full_url == URL and request.get_method() == "GET"
        assert timeout == 60 and headers.get("accept-encoding") == "identity"
        ranged = "range" in headers
        self.requests.append(headers)
        if ranged:
            assert self.responses and self.responses[0].closed
            assert headers["if-match"] == '"immutable-026b"'
            match = re.fullmatch(r"bytes=(\d+)-(\d+)", headers["range"])
            assert match
            start, end = map(int, match.groups())
            body, status = self.data[start:end + 1], 206
            response_headers = {"ETag": '"immutable-026b"',
                "Content-Length": str(end - start + 1),
                "Content-Range": f"bytes {start}-{end}/{len(self.data)}"}
        else:
            if self.before_full:
                self.before_full()
            body, status = self.data, 200
            response_headers = {"ETag": '"immutable-026b"', "Content-Length": str(len(body))}
        state = {"body": body, "status": status, "headers": response_headers, "final_url": URL}
        if self.mutation:
            self.mutation(ranged, state)
        response = Response(self, **state)
        self.responses.append(response)
        return response


def remote(transport=None, **kwargs):
    transport = transport or Transport()
    options = {"block_size": 64, "cache_blocks": 2, "max_read": 512}
    options.update(kwargs)
    return VerifiedRemoteFile(URL, len(transport.data), hashlib.sha256(transport.data).hexdigest(),
                              opener=transport, **options)


def expect_error(fn, expected=VerificationError):
    try:
        fn()
    except expected as error:
        text = str(error)
        assert URL not in text and "DO_NOT_DISCLOSE_026B" not in text
        return text
    raise AssertionError("Expected refusal")


def case(name, fn):
    try:
        detail = fn()
        CASES.append({"name": name, "passed": True, "detail": detail})
    except Exception as error:
        CASES.append({"name": name, "passed": False,
                      "error": type(error).__name__ + ": " + str(error)})


def fault(name, *, on_range=False, change, expected_fragment=None):
    def test():
        def mutation(ranged, state):
            if ranged == on_range:
                change(state)
        transport = Transport(mutation=mutation)
        obj = None
        try:
            if on_range:
                obj = remote(transport)
                error = expect_error(lambda: obj.read(20))
            else:
                error = expect_error(lambda: remote(transport))
            if expected_fragment:
                assert expected_fragment in error, error
            assert all(response.closed for response in transport.responses)
            return error
        finally:
            if obj is not None:
                obj.close()
    case(name, test)


def main():
    def short_and_seek():
        t = Transport(short_read=7)
        with remote(t) as f:
            assert f.tell() == 0 and f.readable() and f.seekable() and not f.writable()
            assert f.read(170) == DATA[:170]
            assert f.seek(-50, io.SEEK_CUR) == 120 and f.read(100) == DATA[120:220]
            assert f.seek(-93, io.SEEK_END) == len(DATA) - 93
            assert f.read() == DATA[-93:] and f.read(1) == b""
            assert f.seek(0) == 0
            buffer = bytearray(33)
            assert f.readinto(buffer) == 33 and bytes(buffer) == DATA[:33]
            assert len(f._block_hashes) == (len(DATA) + 63) // 64
            for i, digest in enumerate(f._block_hashes):
                assert digest == hashlib.sha256(DATA[i * 64:(i + 1) * 64]).digest()
            receipt = f.receipt()
            assert URL not in json.dumps(receipt) and '"immutable-026b"' not in json.dumps(receipt)
            assert receipt["range_blocks_bound_to_authenticated_stream"] is True
        assert f.closed and f._url is None and not f._cache
        f.close()
        expect_error(lambda: f.read(1), ValueError)
        return receipt
    case("arbitrary_short_reads_seek_readinto_eof_and_block_hashes", short_and_seek)

    def before_auth():
        f = VerifiedRemoteFile.__new__(VerifiedRemoteFile)
        def inspect():
            assert not f.readable() and not f.seekable()
            for action in (lambda: f.seek(0), lambda: f.read(0), f.tell, f.receipt):
                expect_error(action)
        t = Transport(before_full=inspect)
        f.__init__(URL, len(DATA), hashlib.sha256(DATA).hexdigest(), block_size=64,
                   cache_blocks=2, max_read=512, opener=t)
        assert f.read(1) == DATA[:1]
        f.close()
    case("seek_read_tell_receipt_refused_until_whole_digest_verified", before_auth)

    def lru():
        t = Transport()
        with remote(t) as f:
            for block in (0, 1, 0, 2):
                f.seek(block * 64)
                assert f.read(1) == DATA[block * 64:block * 64 + 1]
            assert list(f._cache) == [0, 2]
            assert f.receipt()["range_requests"] == 3
            f.seek(64)
            assert f.read(1) == DATA[64:65]
            assert list(f._cache) == [2, 1] and f.receipt()["range_requests"] == 4
            assert sum(map(len, f._cache.values())) <= 128
        return {"fetched_blocks": 4, "cache_capacity_bytes": 128}
    case("lru_hits_eviction_and_cache_byte_bound", lru)

    def bounds():
        with remote() as f:
            for args in [(-1,), (len(DATA) + 1,), (0, 9), (0, 1.0), (True,), (0, True)]:
                expect_error(lambda args=args: f.seek(*args))
            for size in [-2, 1.5, True, 513, -1]:
                expect_error(lambda size=size: f.read(size))
            assert f.tell() == 0 and f.receipt()["range_requests"] == 0
            assert f.read(0) == b""
    case("strict_seek_types_bounds_and_maximum_return_buffer", bounds)

    def init_failure():
        f = VerifiedRemoteFile.__new__(VerifiedRemoteFile)
        expect_error(lambda: f.__init__("http://invalid/?signature=DO_NOT_DISCLOSE_026B", 0,
                                       hashlib.sha256(b"").hexdigest()))
        f.close()
        f.close()
        assert f.closed and f._url is None
    case("invalid_constructor_cleanup_is_safe_and_idempotent", init_failure)

    def zero_file():
        t = Transport(b"")
        with remote(t) as f:
            assert f.read() == b"" and f.seek(0) == 0
            assert f.receipt()["authenticated_block_count"] == 0
            assert len(t.requests) == 1
    case("zero_byte_authenticated_file", zero_file)

    case("wrong_full_digest_refused", lambda: expect_error(lambda: VerifiedRemoteFile(
        URL, len(DATA), "0" * 64, block_size=64, opener=Transport())))
    fault("full_status_not200", change=lambda s: s.update(status=206))
    fault("full_truncated_body", change=lambda s: s.update(body=s["body"][:-1]))
    fault("full_extra_body", change=lambda s: s.update(body=s["body"] + b"x"))
    fault("full_content_length_mismatch", change=lambda s: s["headers"].update({"Content-Length": "9"}))
    fault("full_non_ascii_content_length", change=lambda s: s["headers"].update({"Content-Length": "٤٨٦٩"}))
    fault("full_encoded_body", change=lambda s: s["headers"].update({"Content-Encoding": "gzip"}))
    for value in [None, "abc", 'W/"abc"', '"a"b"', '"a b"', '"a\tb"', '"a\x7fb"', '"\u0100"']:
        fault("full_invalid_etag_" + repr(value), change=lambda s, value=value: s["headers"].update({"ETag": value}))
    fault("full_https_downgrade", change=lambda s: s.update(final_url="http://objects.invalid/?signature=DO_NOT_DISCLOSE_026B"))
    fault("full_redirect_embedded_credentials", change=lambda s: s.update(final_url="https://user:DO_NOT_DISCLOSE_026B@objects.invalid/a"))

    fault("range_status200_refused", on_range=True, change=lambda s: s.update(status=200))
    fault("range_wrong_content_range_start", on_range=True,
          change=lambda s: s["headers"].update({"Content-Range": "bytes 1-63/4869"}))
    fault("range_wrong_content_range_total", on_range=True,
          change=lambda s: s["headers"].update({"Content-Range": "bytes 0-63/4870"}))
    fault("range_missing_content_range", on_range=True,
          change=lambda s: s["headers"].update({"Content-Range": None}))
    fault("range_wrong_content_length", on_range=True,
          change=lambda s: s["headers"].update({"Content-Length": "65"}))
    fault("range_changed_etag", on_range=True,
          change=lambda s: s["headers"].update({"ETag": '"changed"'}))
    fault("range_encoded_body", on_range=True,
          change=lambda s: s["headers"].update({"Content-Encoding": "br"}))
    fault("range_truncated_body", on_range=True, change=lambda s: s.update(body=s["body"][:-1]))
    fault("range_extra_body", on_range=True, change=lambda s: s.update(body=s["body"] + b"x"))
    fault("range_same_etag_corruption_rejected_by_authenticated_block_hash", on_range=True,
          change=lambda s: s.update(body=bytes([s["body"][0] ^ 1]) + s["body"][1:]),
          expected_fragment="authenticated complete response")
    fault("range_https_downgrade", on_range=True,
          change=lambda s: s.update(final_url="http://objects.invalid/?signature=DO_NOT_DISCLOSE_026B"))

    def omitted_length():
        t = Transport(mutation=lambda ranged, s: s["headers"].update({"Content-Length": None}))
        with remote(t) as f:
            assert f.read(100) == DATA[:100]
    case("optional_content_length_exact_body_and_digest_still_required", omitted_length)
    case("url_in_opener_error_is_redacted", lambda: expect_error(lambda: remote(
        Transport(opener_error=OSError(URL)))))
    case("url_in_http_error_is_redacted", lambda: expect_error(lambda: remote(
        Transport(opener_error=urllib.error.HTTPError(URL, 403, URL, None, None)))))
    case("url_in_stream_error_is_redacted", lambda: expect_error(lambda: remote(
        Transport(stream_error=True))))
    case("transport_cannot_return_above_requested_bound", lambda: expect_error(lambda: remote(
        Transport(short_read=None, oversized_read=True))))

    def zip_integration():
        buffer = io.BytesIO()
        entries = {"source/A.lean": b"def sample : Nat := 7\n", "raw/large.stdout": b"exact log\n" * 1000,
                   "native/sample.bin": bytes(range(256)) * 20}
        with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED) as z:
            for name, body in entries.items():
                z.writestr(name, body)
            z.comment = b"immutable archive comment"
        t = Transport(buffer.getvalue(), short_read=11)
        with remote(t, block_size=128, cache_blocks=3, max_read=8192) as f:
            with zipfile.ZipFile(f) as z:
                assert z.namelist() == list(entries)
                assert z.testzip() is None
                for name, body in entries.items():
                    assert z.read(name) == body
            assert sum(map(len, f._cache.values())) <= 384
            return {"zip_bytes": len(t.data), "members": len(entries), "receipt": f.receipt()}
    case("real_zipfile_members_decompression_crc_and_seek_integration", zip_integration)

    def measured_memory():
        payload = bytes(range(256)) * 8192
        t = Transport(payload, short_read=None)
        tracemalloc.start()
        try:
            with remote(t, block_size=65536, cache_blocks=2, max_read=262144) as f:
                for start in range(0, len(payload), 262144):
                    f.seek(start)
                    assert f.read(262144) == payload[start:start + 262144]
                    assert sum(map(len, f._cache.values())) <= 131072
                peak = tracemalloc.get_traced_memory()[1]
                assert peak < 2 * 1024 * 1024, peak
                assert max(t.read_sizes) <= 65537
                return {"payload_bytes": len(payload), "measured_peak_bytes": peak,
                        "cache_byte_limit": 131072, "maximum_transport_read": max(t.read_sizes)}
        finally:
            tracemalloc.stop()
    case("bounded_stream_cache_and_return_memory", measured_memory)
    report = {"schema": "independent-remote-zip-offline-review-v1",
              "session_id": "sess-20261214-0607-026b", "passed": all(c["passed"] for c in CASES),
              "cases_total": len(CASES), "cases_passed": sum(c["passed"] for c in CASES),
              "scope": "Injected local HTTPS responses and in-memory ZIPs only; no network, archive extraction, Lean or proof execution.",
              "source_sha256": hashlib.sha256(Path(__file__).with_name("remote_zip.py").read_bytes()).hexdigest(),
              "test_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), "cases": CASES}
    Path(__file__).with_name("offline-review.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"passed": report["passed"], "total": len(CASES),
                      "failed": [c for c in CASES if not c["passed"]]}, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
