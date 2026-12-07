export const closeContactSlice = async function closeContactSlice(chunk) {
 const rows=load('tail3900CSPChunks')[chunk],lib=Function(load('tailFullProgram'))(),h=Function(load('wideTailMath').replaceAll('export ','')+'\nreturn horizontalSegments;')(),fit=Function('return '+load('contactCoordinateCSP'))(),hall=Function('return '+load('tailRawHall'))(),allowed=Array.from({length:100},(_,i)=>i+1);
 const positives=new Map(),receipts=[],controls=[];
 for(const[rank,idx,path,sha,ref,src,tiles]of rows){
  const ps=tiles.map(q=>q.slice(1)),tp=ps.map(([x,y,w,h])=>[y,x,h,w]),A=lib.contactEquations(ps,src),B=lib.contactEquations(tp,src),Y=h(ps,src),X=h(tp,src);
  const q=fit({S:src,X,Y,opts:tiles.map(t=>[t[0]])},{limit:50000,capAnswers:1});if(!q.layouts.length)throw Error('source control');controls.push([rank,idx,src,q.states]);
  for(const S of [118,166,250,274,350,470,518,530,562,574]){
   if(tiles.length*10100<S*S)continue;
   const a=lib.rationalCandidates(A,S,allowed),b=lib.rationalCandidates(B,S,allowed),opts=a.labels.map((l,i)=>l.filter(k=>b.labels[i].includes(k)));
   if(!a.frame||!b.frame||opts.some(x=>!x.length)||hall(opts)<tiles.length)continue;
   const z=fit({S,X,Y,opts},{limit:2000000});receipts.push([rank,idx,S,z.states,z.capped,z.geometric,z.layouts.length]);
   for(const c of z.layouts){let m=0n,eps=0n;for(let i=0;i<c.length;i++){m|=1n<<BigInt(c[i][0]-1);if(c[i][3]>c[i][4])eps|=1n<<BigInt(i);}const hx=m.toString(16);positives.set(S+':'+hx,[S,hx,idx,eps.toString(16),c]);}
  }
 }
 const answer={positives:[...positives.values()],receipts,controls};store('tail3900csp'+chunk,answer);text([chunk,answer.positives.length,receipts.length,receipts.filter(a=>a[4]).length]);return answer;
};
