// Exact GF(2) checks, run with node affine_audit.js. All bit vectors are BigInt.
function rank(rows){let p=new Map();for(let x of rows){while(x){let k=x.toString(2).length-1;if(p.has(k))x^=p.get(k);else{p.set(k,x);break}}}return p.size}

function comb(a,k){let out=[];function f(i,t){if(t.length===k){out.push(t);return}for(let j=i;j<=a.length-(k-t.length);j++)f(j+1,[...t,a[j]])}f(0,[]);return out}

function line(a,b,c){return [a^b,a^c,b^c].sort((a,b)=>a-b).join(",")}

function edge(a,b,m){let u=a^b;if(!u)return 0n;let p=31-Math.clz32(u),v=1n<<BigInt((u-1)*m);let x=(a>>p&1)?a^u:a;let j=1;for(let i=0;i<m;i++)if(i!==p){if(x>>i&1)v^=1n<<BigInt((u-1)*m+j);j++}return v}

function tri(t,m,b=0){return edge(t[0]^b,t[1]^b,m)^edge(t[0]^b,t[2]^b,m)^edge(t[1]^b,t[2]^b,m)}

function test(A,m){let ts=comb(A,3),ls=[...new Set(ts.map(t=>line(...t)))],ind=new Map(ls.map((l,i)=>[l,i])),sr=t=>1n<<BigInt(ind.get(line(...t)));let R=ts.map(t=>tri(t,m)),S=ts.map(t=>tri(t,m)^(sr(t)<<BigInt(((1<<m)-1)*m)));let old=comb(A,4).map(q=>comb(q,3).reduce((a,t)=>a^sr(t),0n));return [rank(S)-rank(R),rank(old),rank(R)]}

function grid(A,B,m){let pa=comb(A,2),pb=comb(B,2),ta=comb(A,3),tb=comb(B,3);let da=rank(A.map(BigInt)),db=rank(B.map(BigInt));let p=new Set(pa.map(([x,y])=>x^y)).size,q=new Set(pb.map(([x,y])=>x^y)).size;let rows=[];for(let [x,y] of pa)for(let [z,w] of pb)rows.push(edge(x^z,y^z,m)^edge(y^z,y^w,m)^edge(y^w,x^w,m)^edge(x^w,x^z,m));let rr=rank(rows);if(rr!==p*db+q*da-da*db)throw Error("rect rank");let base=rows.slice(),aug=rows.slice();let keys=new Map();let shift=((1<<m)-1)*m;for(let [T,other,tag] of [[ta,B,"A"],[tb,A,"B"]])for(let t of T){let key=tag+line(...t);if(!keys.has(key))keys.set(key,keys.size);let bit=1n<<BigInt(shift+keys.get(key));for(let z of other){let v=tri(t,m,z);base.push(v);aug.push(v^bit)}}let [ca,_,ra]=test(A,m),[cb,__,rb]=test(B,m);let r=rank(base);if(r!==rr+ra+rb||rank(aug)-r!==ca+cb)throw Error("mixed rank");let sidon=p===pa.length&&q===pb.length;if(sidon){let a=A.length,b=B.length,K=b*pa.length+a*pb.length-a*b+1;let loss=(pa.length-a+1)*(b-1-db)+(pb.length-db)*(a-1-da);if(K-r!==loss||loss<0)throw Error("Sidon loss")}return sidon}

function audit(){let state=1234567;function rand(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>12)%n}function part(m){let n=1<<m,sz=1+rand(Math.min(n,10));let s=new Set([0]);while(s.size<sz)s.add(rand(n));return [...s]}
let hist={},w=null;for(let mask=1;mask<65536;mask++){if(!(mask&1))continue;let A=Array.from({length:16},(_,i)=>i).filter(i=>mask>>i&1);if(A.length<4||A.length>9)continue;let [r,t]=test(A,4);hist[r-t]=(hist[r-t]||0)+1;if(r>t&&!w)w={A,r,t}}
let randomHist={};for(let i=0;i<1500;i++){let m=5+i%2,a=4+rand(15),A=new Set([0]);while(A.size<a)A.add(rand(1<<m));let [r,t]=test([...A],m);randomHist[r-t]=(randomHist[r-t]||0)+1;if(r>t&&!w)w={m,A:[...A],r,t}}
let grids=0,sidon=0;for(let a=0;a<8;a++)for(let b=0;b<8;b++){let A=[0,...[1,2,3].filter((_,i)=>a>>i&1)],B=[0,...[1,2,3].filter((_,i)=>b>>i&1).map(x=>x<<2)];sidon+=Number(grid(A,B,4));grids++}
for(let i=0;i<600;i++){let d=1+rand(4),e=1+rand(4);let A=part(d),B=part(e).map(x=>x<<d);sidon+=Number(grid(A,B,d+e));grids++}
return {anchored_F2_4:hist,seeded_F2_5_6:randomHist,first_strict_feasibility_gap:w,disjoint_span_grid_checks:grids,sidon_checks:sidon}}
console.log(JSON.stringify(audit(),null,2));
