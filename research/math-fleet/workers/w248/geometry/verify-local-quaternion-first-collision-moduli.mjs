function localQuaternionReplay(){
 const B=[10n,3n,3n,1n],T=[1n,1n,0n,1n],L=[1n,0n,1n,1n],S=[0n,-1n,1n,0n],I=[1n,0n,0n,1n];const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],tr=A=>A[0]+A[3],transpose=A=>[A[0],A[2],A[1],A[3]],inv=A=>[A[3],-A[1],-A[2],A[0]],red=(a,q)=>(a%q+q)%q,mod=(A,q)=>A.map(z=>red(z,q)).join(','),sh=a=>[1n,a,0n,1n];function pow(A,t){let V=I;for(;t;t=Math.floor(t/2)){if(t%2)V=mul(V,A);A=mul(A,A);}return V;}
 const result=[];for(const [q0,target] of [[2,I],[2,T],[3,L],[5,mul(L,T)]]){
 const q=BigInt(q0),dis=new Map([[mod(I,q),I]]),queue=[I];for(let i=0;i<queue.length;i++)for(const a of [T,L]){const v=mul(queue[i],a),k=mod(v,q);if(!dis.has(k)){dis.set(k,v);queue.push(v);}}
 let period=1;while(mod(pow(B,period),q)!==mod(I,q))period++;
 const J=15,h=2,N=pow(B,4*(J+12+2*q0+3*period+10*h))[0],groups=new Map(),levels=new Set(),C=mul(T,B);let count=0;
 function visit(j,left,W){if(left>J-j)return;if(j<J){visit(j+1,left,mul(W,B));if(left)visit(j+1,left-1,mul(W,C));return;}count++;
 const D=dis.get(mod(mul(inv(W),target),q)),U=mul(W,D),V=mul(U,transpose(U)),f=(P,a)=>tr(mul(P,mul(mul(sh(a),V),transpose(sh(a))))),step=pow(B,2*period),start=12n*q;let t=2*period,P=step;
 while(f(mul(P,step),start)<=N){P=mul(P,step);t+=2*period;}
 let lo=12n,hi=12n;while(f(P,hi*q)<N)hi*=2n;while(lo<hi){const c=(lo+hi)/2n;if(f(P,c*q)<N)lo=c+1n;else hi=c;}
 const a=lo*q,X=mul(mul(pow(B,t/2),sh(a)),U),G=mul(X,transpose(X)),n=tr(G),sq=mul(G,G),sg=mul(S,G),gs=mul(G,S);
 if(mod(X,q)!==mod(target,q)||red(n-tr(mul(target,transpose(target))),q)!==0n||n<N||n>=2n*N||mod(sq,n)!==mod(I.map(v=>-v),n)||mod(gs,n)!==mod(sg.map(v=>-v),n)||4n*G[1]<=n||3n*G[1]>n)throw Error('physical quaternion witness');
 const quaternion=[I,S,G,gs].flatMap(A=>[mod(A,n),mod(A.map(z=>-z),n)]);if(new Set(quaternion).size!==8)throw Error('not eight elements');
 const a0=X[0],b=X[1],c=X[2],d=X[3];if((a0+d)**2n+(b-c)**2n!==n+2n||(a0-d)**2n+(b+c)**2n!==n-2n)throw Error('norm representation');levels.add(String(n));const id=mod(W,q)+';'+t+';'+a,lk=String(n);if(!groups.has(id))groups.set(id,new Map());const g=groups.get(id);g.set(lk,1+(g.get(lk)||0));if(g.get(lk)>2)throw Error('trace multiplicity');
 }
 visit(0,h,I);result.push({congruenceModulus:q0,inputMatrix:target.map(Number),traceResidue:Number(red(tr(mul(target,transpose(target))),q)),period,J,h,defectWordsChecked:count,distinctPhysicalLevels:levels.size,groupSize:queue.length,intervalStart:String(N)});
 }return result;
}
console.log(JSON.stringify(localQuaternionReplay(),null,2));
