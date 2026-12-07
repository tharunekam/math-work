function enumerateH7(){
const N=7,P=Array.from({length:128},(_,x)=>x).filter(x=>{let k=0;for(let n=x;n;n&=n-1)k++;return k===2}).sort((a,b)=>a-b),pop=Array.from({length:128},(_,x)=>{let n=0;for(;x;x&=x-1)n++;return n;});
const perms=[];function perm(t,rest){if(!rest.length){const m=Array(128).fill(0);for(let z=1;z<128;z++){let b=z&-z;m[z]=m[z^b]|1<<t[31-Math.clz32(b)];}perms.push(m);return;}for(const v of rest)perm(t.concat(v),rest.filter(w=>w!==v));}perm([],[0,1,2,3,4,5,6]);
const rows=[],counts={partial:0,complete:0,match:0,duplicates:0,forbidden:0};
for(let a=0;a<=3;a++)for(let b=a;b<=3;b++)for(let inter=0;inter<=a;inter++){
 const A=(1<<a)-1,B=((1<<inter)-1)|(((1<<(b-inter))-1)<<a),base=Array.from({length:7},(_,i)=>3-(A>>i&1)-(B>>i&1)),H=[A,B];
 const aut=perms.filter(p=>p[A]===A&&p[B]===B||a===b&&p[A]===B&&p[B]===A).map(p=>P.map(v=>P.indexOf(p[v])));
 const good=P.map(v=>H.every(h=>pop[h&~v]<=2)),edges=[],rem=base.slice(),minimum=10-a-b;
 function canonical(list){const L=list.length;for(const g of aut){const Y=list.map(k=>g[k]).sort((u,v)=>u-v);for(let i=0;i<L;i++){if(Y[i]<list[i])return false;if(Y[i]>list[i])break;}}return true;}
 function go(start){
 counts.partial++;if(edges.length>=minimum){
 const k=edges.length,isol=11-k-rem.reduce((u,v)=>u+v,0),singles=rem.flatMap((num,i)=>Array(num).fill(1<<i));
 if(isol>=0){counts.complete++;const specs=[A,B,...edges.map(k=>P[k]),...singles,...Array(isol).fill(0)];
 const holeWord=Array.from({length:7},(_,bit)=>specs.reduce((mask,s,i)=>mask|((s>>bit&1)<<i),0));if(new Set(holeWord).size===7){
 rows.push({A,B,k,isolates:isol,signatures:specs,holes:holeWord});
 }else counts.duplicates++;}
 }
 if(edges.length===11||edges.length+Math.floor(rem.reduce((a,b)=>a+b,0)/2)<minimum)return;
 for(let i=start;i<P.length;i++){if(!good[i])continue;const u=31-Math.clz32(P[i]&-P[i]),v=31-Math.clz32(P[i]^(1<<u));if(!rem[u]||!rem[v])continue;
 let bad=false;for(let p=0;p<edges.length&&!bad;p++){const e=P[edges[p]];if(e&P[i])continue;
 if(H.some(h=>pop[h&~(P[i]|e)]>1)){bad=true;break;}
 for(let q=0;q<p;q++)if(!(P[edges[q]]&(P[i]|e))){bad=true;break;}}
 if(bad){counts.match++;continue;}
 edges.push(i);if(canonical(edges)){rem[u]--;rem[v]--;go(i);rem[u]++;rem[v]++;}edges.pop();
 }
 }go(0);
}
return {counts,rows};
}
console.log(JSON.stringify(enumerateH7(),null,2));
