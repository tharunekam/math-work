const Z=BigInt;
function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function modtables(list){return list.map(p=>{const sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;let rows=[];for(let t=0;t<p;t++){let b=(12*t+7)%p,c=(12*t*t+19*t+8)%p,vals=new Uint8Array(p);for(let x=0;x<p;x++)vals[x]=sq[(1+x)*(1+b*x)%p*(1+c*x)%p];let words=new Uint32Array(p);for(let w=0;w<p;w++)for(let i=0;i<32;i++)if(vals[(1+32*w+i)%p])words[w]|=1<<i;rows.push({vals,words})}return {p,rows}})}
const first=modtables([64,63,65,187,437,29,31,37]),last=modtables([41,43,47,53,59,61,67,71,73,79,83,89,97,101]);
function familyRange(l,h,N){let W=Math.ceil(N/32),plus=0,squareChecks=0,total=N*(h-l+1),four=[],five=[],six=[];for(let t=l;t<=h;t++){let pooled=last.map(r=>r.rows[t%r.p].vals),p0=first.map(r=>r.rows[t%r.p].words),pos=Array(first.length).fill(0);let T=Z(t),b=12n*T+7n,c=12n*T*T+19n*T+8n,s2=33n*T*T+46n*T+17n,s=root(s2),H=(16n*T*T+20n*T+5n)*(144n*T**3n+276n*T*T+157n*T+24n),seeds=[T,4n*T+1n,H];if(s*s===s2)seeds.push((21n*T+13n-3n*s)/2n,(21n*T+13n+3n*s)/2n);let known=new Set(seeds.map(String)),extra=[];
for(let w=0;w<W;w++){let u=-1;for(let j=0;j<first.length;j++){u&=p0[j][pos[j]];if(++pos[j]===first[j].p)pos[j]=0}while(u){let low=u&-u,k=31-Math.clz32(low),xx=1+32*w+k;u=(u^low)>>>0;if(xx>N||xx===t||xx===4*t+1)continue;let ok=true;for(let j=0;j<last.length;j++){if(!pooled[j][xx%last[j].p]){ok=false;break}}if(!ok)continue;let x=Z(xx),P=(1n+x)*(1n+b*x)*(1n+c*x);squareChecks++;if(root(P)**2n===P&&!known.has(String(x))){extra.push(xx);known.add(String(x));plus++}}}
let pair={t,extra,marks:[...known].map(String)};if(known.size>=4)four.push(pair);if(known.size>=5)five.push(pair);if(known.size>=6)six.push(pair)}return{l,h,N,total,plus,squareChecks,four,five,six}}

const data=familyRange(1,50000,65536);
console.log(JSON.stringify(data,null,2));
