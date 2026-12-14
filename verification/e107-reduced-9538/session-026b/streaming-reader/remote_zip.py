"""Bounded, digest-verified read-only HTTPS file for zipfile.ZipFile.

Authored by sess-20261214-0607-026b. No archive code is executed or extracted.
The full response is streamed through SHA256 before any random access. Every
later byte range requires the same strong HTTP ETag, exact Content-Range, and
its SHA256 block identity retained from that authenticated complete stream.
Signed URLs stay in memory and are deliberately absent from diagnostics.
"""

from collections import OrderedDict
import hashlib
import io
import re
import urllib.error
import urllib.parse
import urllib.request


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


class VerifiedRemoteFile(io.RawIOBase):
    """Stream-authenticate a complete immutable response, then read ranges.

    ``opener`` is injectable for offline transport tests only. Production uses
    urllib's normal certificate-verifying HTTPS implementation. The cache keeps
    at most cache_blocks * block_size bytes. Temporary buffers are bounded by
    two read-sized buffers and a few blocks; each returned read is at most
    max_read. A 32-byte SHA256 identity (plus Python overhead) is retained per
    authenticated block. All final response URLs must remain HTTPS.
    """

    def __init__(self, url, size, sha256, *, block_size=1024 * 1024,
                 cache_blocks=8, max_read=64 * 1024 * 1024, timeout=60,
                 opener=None):
        super().__init__()
        self._cache = OrderedDict()
        self._url, self._etag = None, None
        self._verified = False
        self._block_hashes = ()
        require(isinstance(url, str), "Expected an HTTPS file reference")
        try:
            parsed = urllib.parse.urlsplit(url)
        except Exception:
            raise VerificationError("Expected an HTTPS file reference") from None
        require(parsed.scheme == "https" and bool(parsed.hostname)
                and parsed.username is None and parsed.password is None
                and not parsed.fragment, "Expected an HTTPS file reference")
        require(type(size) is int and size >= 0, "Invalid expected file size")
        require(isinstance(sha256, str)
                and re.fullmatch(r"[0-9a-f]{64}", sha256) is not None,
                "Invalid expected SHA256")
        require(type(block_size) is int and 0 < block_size <= 8 * 1024 * 1024,
                "Invalid range block size")
        require(type(cache_blocks) is int and 0 < cache_blocks <= 32,
                "Invalid bounded range cache")
        require(type(max_read) is int and block_size <= max_read <= 64 * 1024 * 1024,
                "Invalid maximum read size")
        self._url, self._opener = url, opener or urllib.request.urlopen
        self._size, self._expected_sha = size, sha256
        self._block_size, self._cache_blocks = block_size, cache_blocks
        self._max_read, self._timeout = max_read, timeout
        self._position = 0
        self._range_requests = 0
        self._range_bytes = 0
        self._verify_complete_response()

    def _open(self, headers):
        try:
            request = urllib.request.Request(self._url, headers=headers, method="GET")
            response = self._opener(request, timeout=self._timeout)
        except urllib.error.HTTPError as error:
            raise VerificationError("HTTP file transport failed: status " + str(error.code)) from None
        except Exception:
            raise VerificationError("HTTPS file transport failed") from None
        try:
            final = urllib.parse.urlsplit(response.geturl())
            require(final.scheme == "https" and bool(final.hostname)
                    and final.username is None and final.password is None
                    and not final.fragment, "HTTPS response was redirected to an unsafe location")
        except Exception:
            try:
                response.close()
            except Exception:
                pass
            raise VerificationError("HTTPS response was redirected to an unsafe location") from None
        return response

    @staticmethod
    def _etag_header(response):
        value = response.headers.get("ETag")
        require(isinstance(value, str)
                and re.fullmatch(r'"[\x21\x23-\x7e\x80-\xff]*"', value) is not None,
                "Missing strong immutable-response ETag")
        return value

    @staticmethod
    def _read_transport(response, count):
        try:
            data = response.read(count)
        except Exception:
            raise VerificationError("HTTPS response stream failed") from None
        require(type(data) is bytes and len(data) <= count,
                "HTTPS stream violated its bounded byte read")
        return data

    @staticmethod
    def _identity_encoding(response):
        require(response.headers.get("Content-Encoding", "identity").lower() == "identity",
                "Unexpected HTTP content encoding")

    def _verify_complete_response(self):
        digest, count = hashlib.sha256(), 0
        block_digest, block_count, block_hashes = hashlib.sha256(), 0, []
        with self._open({"Accept-Encoding": "identity"}) as response:
            require(response.status == 200, "Full-file request was not a complete HTTP response")
            self._identity_encoding(response)
            self._etag = self._etag_header(response)
            length = response.headers.get("Content-Length")
            if length is not None:
                require(re.fullmatch(r"[0-9]+", length) is not None and int(length) == self._size,
                        "Full response length differs from the authenticated size")
            while True:
                block = self._read_transport(response, self._block_size)
                if not block:
                    break
                count += len(block)
                require(count <= self._size, "Full response exceeds the authenticated size")
                digest.update(block)
                offset = 0
                while offset < len(block):
                    amount = min(self._block_size - block_count, len(block) - offset)
                    block_digest.update(block[offset:offset + amount])
                    offset += amount
                    block_count += amount
                    if block_count == self._block_size:
                        block_hashes.append(block_digest.digest())
                        block_digest, block_count = hashlib.sha256(), 0
        require(count == self._size, "Incomplete full response")
        require(digest.hexdigest() == self._expected_sha, "Full response SHA256 mismatch")
        if block_count:
            block_hashes.append(block_digest.digest())
        require(len(block_hashes) == (self._size + self._block_size - 1) // self._block_size,
                "Authenticated block inventory differs")
        self._block_hashes = tuple(block_hashes)
        self._verified = True

    def _block(self, number):
        require(self._verified, "Random access before full-file authentication")
        if number in self._cache:
            self._cache.move_to_end(number)
            return self._cache[number]
        start = number * self._block_size
        end = min(self._size, start + self._block_size) - 1
        require(0 <= start <= end < self._size, "Range is outside the authenticated file")
        headers = {"Range": "bytes=" + str(start) + "-" + str(end),
                   "If-Match": self._etag, "Accept-Encoding": "identity"}
        with self._open(headers) as response:
            require(response.status == 206, "Server did not honor the bounded byte range")
            self._identity_encoding(response)
            require(self._etag_header(response) == self._etag, "Response changed after full authentication")
            content_range = "bytes " + str(start) + "-" + str(end) + "/" + str(self._size)
            require(response.headers.get("Content-Range") == content_range, "Incorrect Content-Range")
            length = response.headers.get("Content-Length")
            if length is not None:
                require(re.fullmatch(r"[0-9]+", length) is not None and int(length) == end - start + 1,
                        "Incorrect range response length")
            data = bytearray()
            while len(data) <= end - start + 1:
                remaining = end - start + 2 - len(data)
                part = self._read_transport(response, remaining)
                if not part:
                    break
                data.extend(part)
                require(len(data) <= end - start + 1, "Range response exceeds its exact boundary")
            require(len(data) == end - start + 1, "Truncated range response")
        data = bytes(data)
        require(hashlib.sha256(data).digest() == self._block_hashes[number],
                "Range bytes differ from the authenticated complete response")
        self._range_requests += 1
        self._range_bytes += len(data)
        self._cache[number] = data
        self._cache.move_to_end(number)
        while len(self._cache) > self._cache_blocks:
            self._cache.popitem(last=False)
        return data

    def readable(self):
        return not self.closed and self._verified

    def seekable(self):
        return not self.closed and self._verified

    def writable(self):
        return False

    def tell(self):
        self._checkClosed()
        require(self._verified, "Random access before full-file authentication")
        return self._position

    def seek(self, offset, whence=io.SEEK_SET):
        self._checkClosed()
        require(self._verified, "Random access before full-file authentication")
        require(type(offset) is int, "Invalid seek offset")
        require(type(whence) is int and whence in (io.SEEK_SET, io.SEEK_CUR, io.SEEK_END),
                "Invalid seek origin")
        base = 0 if whence == io.SEEK_SET else self._position if whence == io.SEEK_CUR else self._size
        target = base + offset
        require(0 <= target <= self._size, "Seek outside authenticated file")
        self._position = target
        return target

    def read(self, size=-1):
        self._checkClosed()
        require(self._verified, "Random access before full-file authentication")
        require(type(size) is int, "Invalid read size")
        require(size >= -1, "Negative read size")
        if size == -1:
            size = self._size - self._position
        size = min(size, self._size - self._position)
        require(size <= self._max_read, "Requested read exceeds bounded memory limit")
        pieces, remaining = [], size
        while remaining:
            number, within = divmod(self._position, self._block_size)
            block = self._block(number)
            amount = min(remaining, len(block) - within)
            require(amount > 0, "No progress reading authenticated range")
            pieces.append(block[within:within + amount])
            self._position += amount
            remaining -= amount
        return b"".join(pieces)

    def readinto(self, buffer):
        data = self.read(len(buffer))
        buffer[:len(data)] = data
        return len(data)

    def receipt(self):
        """Public verification facts; deliberately no signed URL or raw ETag."""
        require(self._verified, "No receipt before full-file authentication")
        return {"schema": "sha256-etag-bounded-https-file-v1",
                "full_response_verified": self._verified,
                "bytes": self._size, "sha256": self._expected_sha,
                "strong_etag_sha256": hashlib.sha256(self._etag.encode()).hexdigest(),
                "authenticated_block_count": len(self._block_hashes),
                "block_index_sha256": hashlib.sha256(b"".join(self._block_hashes)).hexdigest(),
                "range_blocks_bound_to_authenticated_stream": True,
                "range_requests": self._range_requests, "range_bytes": self._range_bytes,
                "cache_blocks": self._cache_blocks, "block_size": self._block_size,
                "max_read": self._max_read, "artifact_code_executed": False}

    def close(self):
        cache = getattr(self, "_cache", None)
        if cache is not None:
            cache.clear()
        self._url = None
        super().close()
