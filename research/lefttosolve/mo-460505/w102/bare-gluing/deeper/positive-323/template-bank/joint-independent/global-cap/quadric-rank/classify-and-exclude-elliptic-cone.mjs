// Exact finite certificate for the rank-six elliptic short-cap case.
// Run with node classify-and-exclude-elliptic-cone.mjs. No external inputs.

function rrefPolar(n,sign){
 const size=3**n,POW=Array.from({length:n},(_,i)=>3**i),digits=Array.from({length:size},(_,x)=>POW.map(p=>(x/p|0)%3)),ng=digits.map(v=>v.reduce((k,x,i)=>k+(3-x)%3*POW[i],0)),q=digits.map(v=>v.reduce((k,x,i)=>k+x*x*(i===n-1?sign:1),0)%3),repr=x=>Math.min(x,ng[x]),orth=(a,b)=>digits[a].reduce((k,x,i)=>k+x*digits[b][i]*(i===n-1?sign:1),0)%3===0;
 const U=[[],[],[],[]];for(let k=1;k<=Math.min(n,3);k++){const rows=Array(k).fill(0),piv=[];
 function choose(j,low){if(j<k){for(let p=low;p<=n-(k-j);p++){piv.push(p);choose(j+1,p+1);piv.pop();}return;}
 let gener=Array.from({length:k},(_,r)=>{let A=[POW[piv[r]]];for(let c=piv[r]+1;c<n;c++)if(!piv.includes(c))A=A.flatMap(t=>[t,t+POW[c],t+2*POW[c]]);return A.filter(t=>!q[t]);});
 function visit(r){if(r===k){U[k].push(rows.slice());return;}for(let v of gener[r]){let ok=true;for(let s=0;s<r;s++)if(!orth(v,rows[s])){ok=false;break;}if(ok){rows[r]=v;visit(r+1);}}}visit(0);}
 choose(0,0);}
 function points(basis){let k=basis.length,out=[];for(let x=1;x<3**k;x++){let co=Array.from({length:k},(_,i)=>(x/3**i|0)%3);if(co.find(t=>t)!==1)continue;
 let pp=0;for(let j=0;j<n;j++){let v=0;for(let i=0;i<k;i++)v+=co[i]*digits[basis[i]][j];pp+=(v%3)*POW[j];}out.push(repr(pp));}return out;}
 const hit=new Map(U[1].map(b=>[repr(b[0]),[0,0]])),lineByPair=new Map,through=[];
 U[2].forEach((basis,i)=>{const A=points(basis);for(let a of A){hit.get(a)[0]++;for(let b of A)if(a<b)lineByPair.set(a*size+b,i);}through[i]=0;});
 for(let basis of U[3]){let A=points(basis),edges=new Set;for(let a of A){hit.get(a)[1]++;for(let b of A)if(a<b){let l=lineByPair.get(a*size+b);if(l===undefined)throw Error('missing isotropic line');edges.add(l);}}if(edges.size!==13)throw Error('local projective plane');for(let k of edges)through[k]++;}
 function count(T){let freq={};for(let x of T)freq[x]=1+(freq[x]||0);return freq;}
 return {points:U[1].map(b=>repr(b[0])),lines:U[2].map(b=>points(b)),planes:U[3].map(b=>points(b))};
}

function codeForLines(geometry){
 const places=new Map(geometry.points.map((p,i)=>[p,i])),columns=geometry.points.length;
 const rows=geometry.lines.map(l=>l.reduce((bits,p)=>bits|(1n<<BigInt(places.get(p))),0n));let pivot=[],rank=0;
 for(let col=0;col<columns;col++){let bit=1n<<BigInt(col),j=rows.findIndex((r,i)=>i>=rank&&!!(r&bit));if(j<0)continue;[rows[rank],rows[j]]=[rows[j],rows[rank]];
 for(let i=0;i<rows.length;i++)if(i!==rank&&(rows[i]&bit))rows[i]^=rows[rank];pivot.push(col);rank++;}
 const free=Array.from({length:columns},(_,i)=>i).filter(i=>!pivot.includes(i));
 const basis=free.map(k=>{let v=1n<<BigInt(k);for(let j=0;j<rank;j++)if(rows[j]&(1n<<BigInt(k)))v|=1n<<BigInt(pivot[j]);return v.toString(16);});return{rank,free,basis};
}

function allHyperovals(geom,code,begin,past){const points=geom.points,ix=new Map(points.map((x,i)=>[x,i])),lines=geom.lines.map(L=>L.map(x=>ix.get(x))),rows=code.basis.map(h=>[0,1,2,3].map(i=>Number((BigInt('0x'+h)>>BigInt(i*32))&0xffffffffn)>>>0)),bits=new Uint32Array(4),valid=[],hist={},weightDist={},bipartite={};
 const pop=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 const lineW=lines.map(L=>{let a=new Uint32Array(4);for(let x of L)a[x>>>5]|=1<<(x&31);return a;});
 const g=begin^(begin>>>1);for(let i=0;i<rows.length;i++)if((g>>>i)&1)for(let j=0;j<4;j++)bits[j]^=rows[i][j];const member=x=>(bits[x>>>5]>>>(x&31))&1;
 for(let n=begin;n<past;n++){if(n!==begin){let i=31-Math.clz32(n&-n);for(let j=0;j<4;j++)bits[j]^=rows[i][j];}let w=pop(bits[0])+pop(bits[1])+pop(bits[2])+pop(bits[3]);weightDist[w]=(weightDist[w]||0)+1;if(w===0)continue;
 let good=true;for(let L of lineW)if(!((L[0]&~bits[0])|(L[1]&~bits[1])|(L[2]&~bits[2])|(L[3]&~bits[3]))){good=false;break;}if(!good)continue;hist[w]=(hist[w]||0)+1;
 let adj=Array.from({length:112},()=>[]);for(let L of lines){let t=L.filter(x=>!member(x));if(t.length===2){adj[t[0]].push(t[1]);adj[t[1]].push(t[0]);}else if(t.length!==4)throw Error('non-even incidence');}
 let col=new Int8Array(112).fill(-1),components=[];for(let x=0;good&&x<112;x++)if(!member(x)&&col[x]<0){let stack=[x],A=[[],[]];col[x]=0;while(stack.length&&good){let a=stack.pop();A[col[a]].push(a);for(let y of adj[a]){if(col[y]===col[a]){good=false;break;}if(col[y]===-1){col[y]=1-col[a];stack.push(y);}}}components.push(A);}
 if(good){bipartite[w]=(bipartite[w]||0)+1;valid.push([n,w,components.length]);}}
 return {begin,past,weightDist,hist,bipartite,valid};}

function occupancies(geom,code,grayIndex){const N=112,ix=new Map(geom.points.map((p,i)=>[p,i])),L=geom.lines.map(a=>a.map(x=>ix.get(x)));let mask=0n,gray=grayIndex^(grayIndex>>>1);for(let j=0;j<code.basis.length;j++)if((gray>>>j)&1)mask^=BigInt('0x'+code.basis[j]);let S=Array.from({length:N},(_,i)=>Number((mask>>BigInt(i))&1n)),adj=Array.from({length:N},()=>[]),rests=[];for(let l of L){let q=l.filter(i=>!S[i]);if(q.length===2){adj[q[0]].push(q[1]);adj[q[1]].push(q[0]);}else if(q.length===4)rests.push(q);else throw Error('not hyperoval');}let idx=new Int8Array(N).fill(-1),color=new Uint8Array(N),h=0;for(let i=0;i<N;i++)if(!S[i]&&idx[i]<0){let q=[i];idx[i]=h;for(let x of q)for(let y of adj[x])if(idx[y]<0){idx[y]=h;color[y]=1-color[x];q.push(y);}else if(color[x]===color[y])return {bipartite:false,patterns:[]};h++;}let good=[];for(let u=0;u<2**h;u++){if(rests.every(l=>l.reduce((n,x)=>n+(color[x]^((u>>>idx[x])&1)),0)===2))good.push({orientation:u,values:S.map((t,i)=>t?1:2*(color[i]^((u>>>idx[i])&1)))});}
 return {bipartite:true,hyperoval:S.reduce((a,b)=>a+b),components:h,patterns:good};
}

function orbit112(geom,root){const pts=geom.points,ix=new Map(pts.map((x,i)=>[x,i])),tr=pts.map(v=>Array.from({length:6},(_,i)=>Math.floor(v/3**i)%3)),rep=X=>Math.min(...[1,2].map(c=>X.reduceRight((v,i)=>v*3+c*i%3,0)));
const maps=[];for(let j=0;j<8;j++){let map=tr.map(V=>{let b=V.slice();if(j<5)[b[j],b[j+1]]=[b[j+1],b[j]];else if(j===5)b[0]=2*b[0]%3;else if(j===7){for(let k=0;k<6;k+=2){b[k]=(V[k]+V[k+1])%3;b[k+1]=(V[k]+3-V[k+1])%3;}}else{let z=(V[0]+V[1]+V[2]+V[3])%3;for(let k=0;k<4;k++)b[k]=(b[k]+z)%3;}let dst=ix.get(rep(b));if(dst===undefined)throw Error('invalid isometry');return dst;});if(new Set(map).size!==112)throw Error();maps.push(map);}
 let seen=new Set,queue=[];let key=a=>String.fromCharCode(...a);seen.add(key(root));queue.push(root);
 for(let at=0;at<queue.length;at++){let a=queue[at];for(let map of maps){let b=new Uint8Array(112);for(let j=0;j<112;j++)b[map[j]]=a[j];let k=key(b);if(!seen.has(k)){seen.add(k);queue.push(b);}}}
 return {orbit:queue.length,maps};}

function phaseSpace(geometry,values){
 const pts=geometry.points,ix=new Map(pts.map((p,i)=>[p,i])),N=pts.length,group=new Map;
 for(let i=0;i<N;i++)if(values[i])group.set(i,group.size);
 const u=group.size,rel=[];for(let l0 of geometry.lines){let L=l0.map(p=>ix.get(p)),D=L.filter(i=>values[i]===2),O=L.filter(i=>values[i]===1);if(D.length===2&&O.length===0)continue;if(D.length!==1||O.length!==2)throw Error('bad counts');
 let [a,b]=O.map(i=>pts[i]),c=pts[D[0]],sol;
 for(let x=1;x<3;x++)for(let y=1;y<3;y++)if(Array.from({length:6},(_,i)=>{let d=3**i;return (x*Math.floor(a/d)+y*Math.floor(b/d)-Math.floor(c/d))%3===0;}).every(t=>t))sol=[x,y];if(!sol)throw Error('no quotient dependence');
 const row=new Uint8Array(u);row[group.get(D[0])]=2;row[group.get(O[0])]=sol[0];row[group.get(O[1])]=sol[1];rel.push(row);}
 const A=rel.map(r=>r.slice());let rank=0;for(let i=0;i<u;i++){let p=-1;for(let j=rank;j<A.length;j++)if(A[j][i]){p=j;break;}if(p<0)continue;[A[rank],A[p]]=[A[p],A[rank]];if(A[rank][i]===2)for(let j=i;j<u;j++)A[rank][j]=(2*A[rank][j])%3;for(let j=rank+1;j<A.length;j++)if(A[j][i]){let c=3-A[j][i];for(let k=i;k<u;k++)A[j][k]=(A[j][k]+c*A[rank][k])%3;}rank++;}
 return {variables:u,lines:rel.length,rank,dimension:u-rank};
}

function makeTemplate(g,occ){
 const A=[];for(let i=0;i<112;i++){let p=g.points[i],v=occ[i];if(v===1)A.push(p);if(v===2)A.push(p+729,p+2*729);}
 let neg=new Uint16Array(2187);for(let i=1;i<2187;i++)neg[i]=3*neg[i/3|0]+(3-i%3)%3;let rep=x=>Math.min(x,neg[x]);return A.map(rep).sort((a,b)=>a-b);
}

function rrefSeparation(cap){
 const pow=[1,3,9,27,81,243,729],N=2187,member=new Uint8Array(N),neg=new Uint16Array(N),chart=new Uint16Array(81*81),sec=new Uint16Array(N),w=new Int8Array(N);for(let i=1;i<N;i++)neg[i]=3*neg[i/3|0]+(3-i%3)%3;
 for(let x=0;x<81;x++)for(let y=0;y<81;y++)for(let d of [1,3,9,27])chart[81*x+y]+=d*((Math.floor(x/d)+Math.floor(y/d))%3);const plus=(a,b)=>chart[81*(a%81)+b%81]+81*chart[81*(a/81|0)+(b/81|0)],r=a=>Math.min(a,neg[a]);for(let a of cap){if(a!==r(a)||member[a])throw Error('not a projective set');member[a]=1;}for(let j=0;j<cap.length;j++)for(let k=0;k<j;k++)for(let a of [r(plus(cap[j],cap[k])),r(plus(cap[j],neg[cap[k]]))]){if(member[a])throw Error('not a cap');sec[a]++;}
 let sum=0;const dist={},weights={};for(let a=1;a<N;a++)if(a===r(a)&&!member[a]){let d=sec[a];w[a]=[12,15].includes(d)?1:[16,20,40].includes(d)?7:d===36?13:-2;sum+=w[a];dist[d]=(dist[d]||0)+1;weights[w[a]]=(weights[w[a]]||0)+1;}
 let spans=0,host=0,hist={};for(let i=0;i<5;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<7;k++){const free=[i,j,k].map(p=>{let out=[pow[p]];for(let t=p+1;t<7;t++)if(t!==j&&t!==k)out=out.flatMap(x=>[x,x+pow[t],x+2*pow[t]]);return out;});for(let a of free[0])for(let b of free[1]){const K=[a,b,plus(a,b),plus(a,neg[b])];for(let c of free[2]){spans++;let n=member[r(c)],s=w[r(c)];for(let u of K){for(let d of [r(u),r(plus(c,u)),r(plus(c,neg[u]))]){n+=member[d];s+=w[d];}}if(n===4){host++;hist[s]=(hist[s]||0)+1;if(s<0)throw Error('host violates nonnegative certificate');}if(n>4)throw Error('wrong plane bound');}}}
 return {planes:spans,candidate_4short_hosts:host,nonshort_secant_degrees:dist,external_weights:weights,global_weight:sum,host_weight_histogram:hist};
}

const geom=rrefPolar(6,1), code=codeForLines(geom);
function assert(a,message){if(!a)throw Error(message);}
assert(geom.points.length===112&&geom.lines.length===280&&code.rank===91&&code.basis.length===21,'elliptic base');
const weights={}, bipartite={}, compatible={};let assignments=0;
for(let start=0;start<2**21;start+=131072){
 const q=allHyperovals(geom,code,start,start+131072);
 for(const [k,v] of Object.entries(q.hist))weights[k]=(weights[k]||0)+v;
 for(const [k,v] of Object.entries(q.bipartite))bipartite[k]=(bipartite[k]||0)+v;
 for(const [i,w] of q.valid){const p=occupancies(geom,code,i),key=w+':'+p.patterns.length;compatible[key]=(compatible[key]||0)+1;assignments+=p.patterns.length;}
}
assert(JSON.stringify(weights)===JSON.stringify({32:1134,40:4536,56:648}),'hyperovals');
assert(bipartite[32]===1134&&bipartite[40]===4536&&!bipartite[56],'opposite fibre colouring');
assert(compatible['32:12']===1134&&compatible['40:0']===4536&&assignments===13608,'complete occupancies');
const root=occupancies(geom,code,4).patterns[0];assert(root.orientation===236,'canonical root');
const orbit=orbit112(geom,root.values).orbit;assert(orbit===13608,'projective similitude coverage');
const occupied=geom.points.filter((p,i)=>root.values[i]);
let span=new Set([0]);
function coordinateSum(a,b){let c=0;for(let pow=1;pow<729;pow*=3)c+=pow*((Math.floor(a/pow)+Math.floor(b/pow))%3);return c;}
for(const a of occupied){let old=[...span];for(const p of old){let q=coordinateSum(p,a);span.add(q);span.add(coordinateSum(q,a));}}
assert(span.size===729,'occupied vectors span all six quotient coordinates');
const phases=phaseSpace(geom,root.values);
assert(phases.variables===72&&phases.lines===160&&phases.rank===66&&phases.dimension===6,'ternary height equations');
const cap=makeTemplate(geom,root.values), weight=rrefSeparation(cap);
assert(weight.planes===925771&&weight.candidate_4short_hosts===26380&&weight.global_weight===-297,'third-space coverage');
const smallest=Math.min(...Object.keys(weight.host_weight_histogram).map(Number));
assert(smallest===0,'negative individual host weight');
console.log(JSON.stringify({code_rank:code.rank,checked_even_colours:2**21,hyperovals:weights,bipartite,compatible,assignments,orbit,phases,canonical_cap:cap,weight},null,2));
