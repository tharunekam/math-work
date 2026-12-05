"""Decode the exact W244 nine-digit exceptional-prefix list and verify its checksum."""
from base64 import b64decode
from gzip import decompress
from hashlib import sha256
from pathlib import Path
import sys


def varints(data):
    value = shift = 0
    for byte in data:
        value |= (byte & 127) << shift
        if byte < 128:
            yield value
            value = shift = 0
        else:
            shift += 7
    if shift:
        raise ValueError("Truncated variable-length integer")


def main():
    proof_dir = Path(__file__).resolve().parent
    packed = b64decode((proof_dir / 'prefix-9-exceptions.rle.gz.b64').read_bytes())
    assert sha256(packed).hexdigest() == 'c9bbf7c7336dafa598c5793a5763779850adcba5cda63dde641e2ffffbb43f08'
    values = list(varints(decompress(packed)))
    assert len(values) == 2 * 59261
    raw = bytearray()
    end = count = 0
    for gap, length in zip(values[::2], values[1::2]):
        assert gap > 0 and length > 0
        begin = end + gap
        end = begin + length
        assert 100000000 <= begin < end <= 1000000000
        for z in range(begin, end):
            raw.extend(f'{z}\n'.encode())
        count += length
    assert count == 212669
    assert sha256(raw).hexdigest() == '296a3d526ce86e678ec9b5429243287dcb163813669ed56249974a9fc5067903'
    sys.stdout.buffer.write(raw)


if __name__ == '__main__':
    main()
