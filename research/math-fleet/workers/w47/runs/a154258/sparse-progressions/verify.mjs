import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
const dir=path.dirname(fileURLToPath(import.meta.url)),get=p=>JSON.parse(fs.readFileSync(path.join(dir,p),'utf8'));
const report=get('result.json'),groups=get('witness-indices.json').groups;
function modpow(a,b,n){let x=1n;for(a%=n;b;b>>=1n){if(b&1n)x=x*a%n;a=a*a%n}return x}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
const ok=new Set;for(const file of report.certificate_files){for(const [p,rows] of get(file)){if(!Number.isSafeInteger(p)||p<2||ok.has(p))throw Error('prime node');const P=BigInt(p);if(p===2){if(rows.length)throw Error('base');ok.add(p);continue}let prod=1n;const seen=new Set;for(const [q,e,a] of rows){if(!Number.isSafeInteger(q)||!ok.has(q)||seen.has(q)||!Number.isSafeInteger(e)||e<1||!Number.isSafeInteger(a)||a<2||a>=p)throw Error('invalid predecessor');seen.add(q);const A=BigInt(a),Q=BigInt(q);prod*=Q**BigInt(e);if((P-1n)%Q!==0n||modpow(A,P-1n,P)!==1n||gcd((modpow(A,(P-1n)/Q,P)+P-1n)%P,P)!==1n)throw Error('Lucas condition')}if(prod!==P-1n)throw Error('incomplete factorization');ok.add(p);}}
const fib=[0n,1n];let verified=0;for(const [j,g] of groups.entries()){const z=report.groups[j];if(g.first!==z.range[0]||g.step!==z.step||g.indices.length!==z.inputs||g.first+(z.inputs-1)*g.step!==z.range[1])throw Error('progression');for(const [i,[s,t]] of g.indices.entries()){if(!Number.isSafeInteger(s)||!Number.isSafeInteger(t)||s<2||t<2)throw Error('indices');while(fib.length<=Math.max(s,t))fib.push(fib.at(-1)+fib.at(-2));const n=BigInt(g.first)+BigInt(i)*BigInt(g.step),p=n-fib[s]-fib[t]**2n;if((fib[s]%2n===0n&&fib[t]%2n===0n)||p<3n||p%2n!==1n||p>BigInt(Number.MAX_SAFE_INTEGER)||!ok.has(Number(p)))throw Error('witness');verified++}}
if(verified!==report.certified_inputs||ok.size!==report.certificate_nodes)throw Error('totals');console.log(JSON.stringify({verified,prime_nodes:ok.size}));
