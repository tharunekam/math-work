function commonForD(h,d){let f=[0,1];while(f.at(-1)<1e10)f.push(f.at(-1)+f.at(-2));
 const F=new Map(f.slice(2).map((v,i)=>[v,i+2])),sq=new Map(f.slice(2).filter(v=>v<1e7).map((v,i)=>[v*v,i+2]));
 let T=6;while(f[T-4]<=d)T++;const tmax=T-1;let imax=2;while(f[imax-1]<=f[tmax]**2+d)imax++;
 let ord=[],sqr=[];for(const [v] of F)if(F.has(v+d))ord.push(v);for(const [v]of sq)if(sq.has(v+d))sqr.push(v);
 let mixed_square=F.has(d),lines=[];for(const b of sqr)lines.push([0,h-b]);for(const a of ord)lines.push([1,h-a]);if(mixed_square)lines.push([1,h]);
 const S=new Map;for(let s=2;s<=imax;s++)for(let t=2;t<=tmax;t++){let x=f[s]+f[t]**2;if(x%2!==1)continue;if(!S.has(x))S.set(x,[]);S.get(x).push([s,t])}
 const pairs=[],exc=[];for(const [v,labs]of S)if(S.has(v+d)){const on=sqr.some(b=>F.has(v-b))||ord.some(a=>sq.has(v-a))||mixed_square&&sq.has(v);
 pairs.push([v,v+d,labs,S.get(v+d),on]);if(!on)exc.push({v,delta:h-v})}
 return {hlo:h,hhi:h+d,d,tmax,imax,lower_ordinary_at_gap:ord,lower_square_at_gap:sqr,lines,exceptional:exc,pairs}}

console.log(JSON.stringify([[3,8],[3,24],[11,16]].map(([h,d])=>commonForD(h,d)),null,2));
