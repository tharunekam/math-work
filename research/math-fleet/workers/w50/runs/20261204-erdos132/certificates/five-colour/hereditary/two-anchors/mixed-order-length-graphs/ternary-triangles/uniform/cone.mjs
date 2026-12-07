export function chartPieces(A,Q,F){
 const D=3**12,mod=(a,b)=>(a%b+b)%b,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),lcm=(a,b)=>Math.abs(a*b)/gcd(a,b);
 const [a,q]=F,va=a.v[0]||0,vq=q.v[0]||0,L=12*D*lcm(Math.abs(va)||1,Math.abs(vq-va)||1),a0=A*L/4+a.c*(L/D),q0=Q*L/4+q.c*(L/D);
 const cuts=new Set([0,L]);function boundary(t0,v,b){if(!v)return;for(let k=-Math.abs(v)-4;k<=Math.abs(v)+4;k++){const top=b+k*L-t0;if(top%v)throw Error('insufficient denominator');const x=top/v;if(x>0&&x<L)cuts.add(x);}}
 boundary(a0,va,0);boundary(a0,va,L/6);boundary(q0-a0,vq-va,L/6);boundary(q0-a0,vq-va,-L/6);
 const pts=[...cuts].sort((a,b)=>a-b),res=[];
 function test(x,kind){const unit=2*L,tA=mod(2*a0+va*x,unit),tQ=mod(2*q0+vq*x,unit),diff=mod(tQ-tA,unit);
  if(!tA||tA>=unit/6||diff>unit/6&&diff<5*unit/6)return;
  if(kind==='point'){let den=unit/gcd(x,unit);while(den%3===0)den/=3;if(den!==1)return;}
  const mir=mod(tQ-2*tA,unit);
  res.push({kind,x,den:unit,mirror:(kind==='point'||vq===2*va)&&(mir===0?'one':mir===5*unit/6?'tau':false),a:tA,q:tQ});}
 if(!a.v.length){test(0,'point');return res;}
 for(let i=0;i<pts.length;i++){if(pts[i]<L)test(2*pts[i],'point');if(i+1<pts.length)test(pts[i]+pts[i+1],'interval');}
 return res;
}