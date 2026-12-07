# An extended complete interval of prime discriminators for all signed bases

The two independent receipts give the exact upper endpoint. For every admissible signed integer c and every |c| ≤ n between 1024 and that endpoint, the least discriminating modulus is prime. The already checked small cases give the same conclusion for every positive |c| ≤ n below 1024, and the special base-three statement for n=2. The last covered integer currently exceeds 2^1024.

The mathematical implication is the uniform composite exclusion and the safe-prime cover argument in ../../research/signed-safe-prime-cover.md. Each row records a safe prime p between 4n−1 and 6n−6, covering every next integer up to (p+1)/4. At each large prime q=(p−1)/2, the certified two-part 2^e of q−1 exceeds sqrt(q), and the recorded base raised to (q−1)/2 equals −1 modulo q. This proves q prime by forcing each prime divisor to be greater than sqrt(q). The order certificate 2^q=−1 modulo p, together with 3∤p, proves p prime. The verifiers check all range endpoints.

Run both commands in this directory.

    node verify.js cover.json
    python verify.py

The Node checker is the original interval verifier reused without changing its conditions. The Python checker independently checks every certificate and returns the same receipt. The first 601 entries are the earlier complete cover, followed by the new generation. The C++ generator uses GMP with ordinary exact modular exponentiation and throws immediately if output cannot be written. An interrupted exploratory output ended mid-record. The installed cover contains only complete records that subsequently passed both verifiers.
