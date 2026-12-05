const Z=BigInt;
function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function modtables(list){return list.map(p=>{const sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;let rows=[];for(let t=0;t<p;t++){let b=(3*t+1)%p,c=(24*t*t+12*t+1)%p,vals=new Uint8Array(p);for(let x=0;x<p;x++)vals[x]=sq[(1+t*x)*(1+b*x)%p*(1+c*x)%p];let words=new Uint32Array(p);for(let w=0;w<p;w++)for(let i=0;i<32;i++)if(vals[(1+32*w+i)%p])words[w]|=1<<i;rows.push({vals,words})}return {p,rows}})}
const first=modtables([64,63,65,187,437,29,31,37]),last=modtables([41,43,47,53,59,61,67,71,73,79,83,89,97,101]);
function familyRange(l,h,N){let W=Math.ceil(N/32),plus=0,squareChecks=0,total=N*(h-l+1),four=[],five=[],six=[];for(let t=l;t<=h;t++){let pooled=last.map(r=>r.rows[t%r.p].vals),p0=first.map(r=>r.rows[t%r.p].words),pos=Array(first.length).fill(0);let T=Z(t),b=3n*T+1n,c=24n*T*T+12n*T+1n,H=288n*T*T+192n*T+26n,P=6n*T+1n,Q=9n*T+4n,seeds=[2n,8n,H];if(root(P)**2n===P&&root(Q)**2n===Q)seeds.push(3n);let known=new Set(seeds.map(String)),extra=[];
for(let w=0;w<W;w++){let u=-1;for(let j=0;j<first.length;j++){u&=p0[j][pos[j]];if(++pos[j]===first[j].p)pos[j]=0}while(u){let low=u&-u,k=31-Math.clz32(low),xx=1+32*w+k;u=(u^low)>>>0;if(xx>N||xx===2||xx===8)continue;let ok=true;for(let j=0;j<last.length;j++){if(!pooled[j][xx%last[j].p]){ok=false;break}}if(!ok)continue;let x=Z(xx),P=(1n+T*x)*(1n+b*x)*(1n+c*x);squareChecks++;if(root(P)**2n===P&&!known.has(String(x))){extra.push(xx);known.add(String(x));plus++}}}
let pair={t,extra,marks:[...known].map(String)};if(known.size>=4)four.push(pair);if(known.size>=5)five.push(pair);if(known.size>=6)six.push(pair)}return{l,h,N,total,plus,squareChecks,four,five,six}}

const [a=70000, x=65536] = process.argv.slice(2).map(Number);
console.log(JSON.stringify(familyRange(1,a,x)));
