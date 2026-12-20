// Independent rank-four quotient and analytic parity arithmetic regression.
const check = function check(){
 const points=[];for(let x=0;x<81;x++){let v=[x%3,Math.floor(x/3)%3,Math.floor(x/9)%3,Math.floor(x/27)%3];if(v.find(t=>t!==0)===1)points.push(v)}
 const E=[0,1,2,3].map(i=>Array.from({length:4},(_,j)=>+(i===j)));
 const dot=(v,w)=>v.reduce((s,t,i)=>s+t*w[i],0)%3;
 const H=v=>points.reduce((m,w,i)=>dot(v,w)===0?m|(1n<<BigInt(i)):m,0n);
 const pc=x=>{let n=0;while(x){x&=x-1n;n++}return n};
 const L=H(E[0])^H(E[1])^H(E[2]);if(pc(L)!==19||E.slice(0,3).some(v=>pc(L&H(v))!==7))throw Error("pencil dimensions");
 const key=v=>v.join("");
 const excluded=new Set(E.slice(0,3).map(key));const eligible=points.filter(v=>!excluded.has(key(v)));
 const basis=E[3], inside=eligible.filter(v=>v[3]===0),rest=eligible.filter(v=>key(v)!==key(basis));
 const h=new Map(points.map(v=>[key(v),H(v)]));const base=((1n<<40n)-1n)^L;
 let total=0,centre=0,ray=0;const ranks={};
 function rank(vs){let span=new Set(["0000"]);for(const v of vs){const old=[...span];for(const w of old)for(let a=1;a<=2;a++)span.add(v.map((x,i)=>(a*x+Number(w[i]))%3).join(""))}return Math.round(Math.log(span.size)/Math.log(3))}
 function walk(pool,k,start,chosen,mask){if(k===0){total++;if(pc(mask)!==28)return;centre++;const slices=E.slice(0,3).map(v=>pc(mask&H(v)));if(slices.some(x=>x!==6&&x!==8))return;ray++;const r=rank(chosen);ranks[r]=(ranks[r]||0)+1;if(chosen.length!==5||r!==4||slices.some(x=>x!==8))throw Error("unexpected survivor");return}for(let i=start;i<=pool.length-k;i++){const v=pool[i];walk(pool,k-1,i+1,[...chosen,v],mask^h.get(key(v)))}}
 for(const k of [1,3,5]){walk(inside,k,0,[],base);walk(rest,k-1,0,[basis],base^H(basis))}
 if(total!==59918||centre!==1214||ray!==248)throw Error("quotient counts");
 let a=-1,b=1,rows=[];for(let s=1;s<=5;s++){rows.push([s,a,b]);[a,b]=[-a+2*b,a]}
 if(JSON.stringify(rows)!==JSON.stringify([[1,-1,1],[2,3,-1],[3,-5,3],[4,11,-5],[5,-21,11]]))throw Error("convolution");
 // Independently count each signed convolution via all ternary tuples.
 for(const [s,a,b] of rows){let sums=[0,0,0];for(let x=0;x<3**s;x++){let q=x,t=0,sgn=1;for(let j=0;j<s;j++){let d=q%3;q=Math.floor(q/3);t=(t+d)%3;if(d===0)sgn=-sgn} sums[t]+=sgn}if(sums[0]!==a||sums[1]!==b||sums[2]!==b)throw Error("tuple convolution")}
 const ov=(15+19-28)/2, oi=(5+7-8)/2;
 if(ov%2===(3*oi)%2)throw Error("parity obstruction");
 return {total,centre,ray,ranks,rows,points:points.length,pencil:pc(L),slices:E.slice(0,3).map(v=>pc(L&H(v))),overlap:ov,individual:oi};
};
console.log(JSON.stringify(check()));
