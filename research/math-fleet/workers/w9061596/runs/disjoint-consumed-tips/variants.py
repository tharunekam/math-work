"""Parameter sweep of the attachment upper bounds in the signed-prefix recurrence."""
from pathlib import Path
p=Path(__file__).parent
source=(p.parent/'native-replay/tools/replay-1471.mjs').read_text()
source=source.replace('const precision = 88;','''const [depthBound, fan, reach, precision] = process.argv.slice(2).map(Number);
if (depthBound<1 || ![fan,reach,precision].every(x=>Number.isSafeInteger(x) && x>0)) throw Error('invalid bounds');''')
source=source.replace('function pathMass(prime, depth = 3)', 'function pathMass(prime, depth = depthBound)')
source=source.replace('4n * prime + BigInt(depth)', 'BigInt(depthBound+1) * prime + BigInt(depth)')
source=source.replace('divisor <= 4n', 'divisor <= BigInt(fan)').replace('divisor > 4n', 'divisor > BigInt(fan)').replace('5n * prime', 'BigInt(fan+1) * prime')
source=source.replace('8n * end','BigInt(reach) * end')
source=source.replace('const keep = prime > 3n', 'const keep = (prime<=7n || (prime%3n!==0n && prime%5n!==0n && prime%7n!==0n)) && prime > 3n')
source=source.replace('JSON.stringify({precision, nodes', 'JSON.stringify({depthBound,fan,reach,precision, nodes')
(p/'replay-bounds.mjs').write_text(source)
