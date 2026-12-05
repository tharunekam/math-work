const Z=BigInt;
function isqrt(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function square(n){return n>=0n&&isqrt(n)**2n===n}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function rowsAt(t,depth){let v=4n*t+1n,h=3n*t+1n,rows=[],seen=new Set;function add(k,d,label){if(d<=0n)return;let key=String(d);if(seen.has(key))return;seen.add(key);rows.push({k,d,label})}
add(1,1n,'A');
for(let y of [1n,-1n]){let U=1n,V=y;for(let i=1;i<=depth;i++){[U,V]=[(8n*t+1n)*U+4n*t*V,4n*v*U+(8n*t+1n)*V];if((U*U-1n)%t)throw Error('e');let d=(U*U-1n)/t;if(1n+v*d!==V*V)throw Error('e2');add(0,d,'E'+(y>0n?'+':'-')+i)}}
let X=1n,Y=v;for(let i=1;i<2*depth;i++){if(i%2){if(Y%v!==0n)throw Error('b');let d=(h*Y*Y/v-1n)/t;add(2,d,'B'+i)}[X,Y]=[Y,2n*v*Y-X]}
let P=1n,Q=1n;for(let i=1;i<=6*depth-3;i+=2){if(i%3===0){if(P%v!==0n)throw Error('c');let d=(h*(t+1n)*P*P/v-1n)/t;add(3,d,'C'+i)}[P,Q]=[(2n*t+1n)*P+2n*t*Q,2n*(t+1n)*P+(2n*t+1n)*Q]}
return rows}
const primes=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103];
function canonical(rs,marks){let g=rs.map(r=>r.d).reduce(gcd),abc=rs.map(r=>r.d/g).sort((a,b)=>a<b?-1:a>b?1:0);return {abc:abc.map(String),marks:marks.map(x=>x*g).sort((a,b)=>a<b?-1:a>b?1:0).map(String)}}
function rowMasks(rows,N){let words=Math.ceil(N/32);return primes.map(p=>{let sq=new Set(Array.from({length:p},(_,i)=>i*i%p));return rows.map(row=>{let m=Number(row.d%Z(p));let bad=new Uint32Array(words),zero=new Uint32Array(words);for(let x=1;x<=N;x++){let v=(1+m*(x%p))%p;if(v===0)zero[(x-1)>>5]|=1<<((x-1)&31);else if(!sq.has(v))bad[(x-1)>>5]|=1<<((x-1)&31)}return [bad,zero]})})}
function strongAt(T,depth,N){let t=Z(T),v=4n*t+1n,rows=rowsAt(t,depth),masks=rowMasks(rows,N),W=Math.ceil(N/32),hist=Array(12).fill(0),tot=0,direct=0,results=[],three=0,evidence=[],known=new Set([String(t),String(v)]),s2=33n*t*t+46n*t+17n,s=isqrt(s2),oldH=(16n*t*t+20n*t+5n)*(144n*t**3n+276n*t*t+157n*t+24n);
let special=[oldH];if(s*s===s2)special.push((21n*t+13n-3n*s)/2n,(21n*t+13n+3n*s)/2n);
const enabled=new Uint32Array(W),active=new Uint32Array(W);for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++)for(let k=j+1;k<rows.length;k++){let rs=[rows[i],rows[j],rows[k]];if((rs[0].k^rs[1].k^rs[2].k)!==0)continue;tot++;let [a,b,c]=rs.map(r=>r.d).sort((p,q)=>p<q?-1:1);let ds=new Set(known);
const test=x=>{if(x>0n&&!ds.has(String(x))&&square((1n+a*x)*(1n+b*x)*(1n+c*x)))ds.add(String(x))};
for(let x of special)test(x);let reg=c-b-a;if(reg>0n&&reg%(a*b)===0n)test(reg/(a*b));enabled.fill(0xffffffff);if(N%32)enabled[W-1]=2**(N%32)-1;for(let [ii,block]of masks.entries()){let [A,A0]=block[i],[B,B0]=block[j],[C,C0]=block[k];let accum=0;for(let w=0;w<W;w++)accum|=(enabled[w]&=~((A[w]^B[w]^C[w])&~(A0[w]|B0[w]|C0[w])));if(!accum)break}
for(let w=0;w<W;w++){let bits=enabled[w];while(bits){let b=bits&-bits,n=31-Math.clz32(b),x=Z(32*w+n+1);bits=(bits^b)>>>0;direct++;test(x)}}
let marks=[...ds].map(Z);hist[marks.length]++;if(marks.length>=3){three++;if(evidence.length<3)evidence.push({t:String(t),labels:rs.map(r=>r.label),...canonical(rs,marks)})}if(marks.length>=4)results.push({t:String(t),labels:rs.map(r=>r.label),...canonical(rs,marks)})}
return {tot,direct,hist,results,three,evidence}}

const r={models:0,accepted:0,hist:Array(12).fill(0),strong:[]};
for(let t=1;t<=192;t++){const z=strongAt(t,7,8192);r.models+=z.tot;r.accepted+=z.direct;z.hist.forEach((v,i)=>r.hist[i]+=v);r.strong.push(...z.results)}
console.log(JSON.stringify(r,null,2));
