function verify_second_collision_witnesses(t) {
 const I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],u=[1,-1,0,1];const gen={s:S,t:T,u};
 const C=[[10,3,3,1],[7,9,3,4],[4,9,3,7],[1,3,3,10]];
 const mul=([a,b,c,d],[A,B,C,D])=>[a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D],inv=([a,b,c,d])=>[d,-b,-c,a];
 const canonical=x=>x.find(y=>y!==0)>0?x:x.map(z=>-z),cz=x=>canonical(x).join(',');
 const parse=w=>[...w].reduce((p,x)=>mul(p,gen[x]),I);
 const Q=[[I,'']],words=new Map([[cz(I),'']]);for(let i=0;i<Q.length;i++){let [x,s]=Q[i];if(s.length===17)continue;for(const [v,g] of Object.entries(gen)){let y=canonical(mul(x,g)),k=cz(y);if(!words.has(k)){words.set(k,s+v);Q.push([y,s+v]);}}}
 const seen=new Set(),rows=[];for(const [i,side,aWord] of t){const A=parse(aWord),a=(x,y)=>side==='L'?mul(x,y):mul(y,x),end=[];for(const X of [C[i],inv(C[i])]){
  const P=a(A,X),Q=A,k=cz(a(A,mul(X,X))),w=words.get(k);if(!w||!w.includes('s')||cz(parse(w))!==k||w.length>17||seen.has(k))throw Error('bad endpoint');
  seen.add(k);if(Math.max(...Q.map(Math.abs))>1)throw Error('slope bound');
  end.push({P,Q,word_at_j2:w,d:j2len(w),matrix_at_j2:k.split(',').map(Number)});
 }rows.push({i,side,A:aWord,endpoints:end});}function j2len(x){return x.length;}
 if(seen.size!==48)throw Error('not distinct');return rows;
}

const templates=[[0,"L","sts"],[3,"L","u"],[0,"L","s"],[0,"L",""],[0,"R","u"],[0,"R","sus"],[0,"R","t"],[0,"L","u"],[1,"L",""],[1,"R","s"],[1,"R","t"],[1,"L","u"],[2,"L",""],[2,"R","s"],[2,"R","t"],[3,"L","sus"],[2,"L","u"],[3,"L",""],[3,"L","s"],[3,"R","sts"],[3,"R","t"],[2,"L","s"],[1,"L","s"],[0,"L","t"]];
console.log(JSON.stringify(verify_second_collision_witnesses(templates),null,2));
