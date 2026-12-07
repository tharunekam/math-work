function verifySystoleModuli(){
 const B=[10n,3n,3n,1n],T=[1n,1n,0n,1n],I=[1n,0n,0n,1n];
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],tr=A=>A[0]+A[3],transpose=A=>[A[0],A[2],A[1],A[3]];function pow(A,j){let V=I;for(;j;j=Math.floor(j/2)){if(j%2)V=mul(V,A);A=mul(A,A)}return V}
 const out=[];
 for(const [J,h] of [[14,1],[18,2],[22,3],[32,3]]){
 const N=pow(B,4*(J+5*(h+1)))[0],lev=new Set(),groups=new Map(),C=mul(T,B);let cases=0;
 function visit(i,todo,W){if(todo>J-i)return;if(i<J){visit(i+1,todo,mul(W,B));if(todo)visit(i+1,todo-1,mul(W,C));return;}
 cases++;const V=mul(W,transpose(W)),g=(X,a)=>{const E=pow(T,a);return tr(mul(X,mul(mul(E,V),transpose(E))))};let m=1,P=B;while(g(mul(P,B),12)<=N){P=mul(P,B);m++;}let a=12;while(g(P,a)<N)a++;if(a>120)throw Error('bounded quadratic adjustment');const E=pow(T,a),U=mul(mul(E,V),transpose(E)),A=mul(P,U),n=tr(A),sq=mul(A,A);
 if(n<N||n>=2n*N||sq.some((z,i)=>(z+I[i])%n!==0n)||A[0]*A[3]-A[1]*A[2]!==1n||tr(U)>=P[2]/3n)throw Error('principal witness or separated coefficients');
 const key=m+','+a,sk=String(n);if(!groups.has(key))groups.set(key,new Map());const d=groups.get(key);d.set(sk,1+(d.get(sk)??0));if(d.get(sk)>2)throw Error('quadratic multiplicity');lev.add(sk);
 }visit(0,h,I);out.push({J,h,enumerated:cases,levels:lev.size,commonPrefixGroups:groups.size,maxTraceMultiplicityWithinGroup:Math.max(...Array.from(groups.values(),m=>Math.max(...m.values()))),intervalStart:String(N)});
 }
 return out;
}
console.log(JSON.stringify(verifySystoleModuli(),null,2));
