function asymmetricReplay(source,prior,prev,local,baseline){
function patch(a,b){if(!source.includes(a))throw Error("missing patch "+a);source=source.replace(a,b)}
patch("complete=true;","complete=true,ap=Array(12).fill(S),ac=Array(12).fill(0n);");
patch("curve=0n;","curve=0n,extra=[0n,0n,0n];");
const needle="curve=pref*(BigInt(e)*BigInt(e-1)/2n)*pd*pd*power(right,BigInt(e-2),false)/(S*S*S)";
patch(needle,needle+";let bin=BigInt(e)*BigInt(e-1)/2n;for(let m=3;m<=Math.min(e,5);m++){bin=bin*BigInt(e-m+1)/BigInt(m);let term=pref*bin*pd**BigInt(m)*power(right,BigInt(e-m),false)/S**BigInt(m+1);curve+=term;for(let a=2;a<=m-1;a++)extra[a-2]+=term}");
patch("midCorrection[c]=(midCorrection[c]*base+midProd[c]*cor)/S;", "for(let h=0;h<3;h++){let i=3*c+h,d=BigInt(h+5),v=((d-2n)*vals[c]+2n*vals[c+1])/d,bb=power(v,L,false),cc=extra[h]&&L?L*extra[h]*power(v,L-1n,false)/S:0n;ac[i]=(ac[i]*bb+ap[i]*cc)/S;ap[i]=ap[i]*bb/S;}midCorrection[c]=(midCorrection[c]*base+midProd[c]*cor)/S;");
patch("let enhanced=complete?(60n*fsum+8750n*bsum+3500n*ssum)/(105000n*dt):0n;", "let asum=0n;for(let c=0;c<4;c++)asum+=(cuts[c+1]-cuts[c])*(8750n*ac[3*c]+5250n*ac[3*c+1]+3500n*ac[3*c+2]);let enhanced=complete?(60n*fsum+8750n*bsum+3500n*ssum+asum)/(105000n*dt):0n;");
patch("let oldUpper=BigInt(old.upperNumerator),newUpper=oldUpper-delta","if(oldSaving!==BigInt(old.oldSelectedSaving)||newSaving<BigInt(old.newSelectedSaving))throw Error('pinned baseline');delta=newSaving-BigInt(old.newSelectedSaving);let oldUpper=BigInt(old.upperNumerator),newUpper=oldUpper-delta");
return new Function(source+"\nreturn betaCurvatureReplay;")()(prior,prev,local,baseline);
}

function regression(){let gap=0,partial=0;for(let d=1n;d<=20n;d++)for(let v=0n;v<=d;v++)for(let m=2n;m<=40n;m++){let actual=v*d**(m-1n)-v**m,acc=0n;for(let k=1n;k<m;k++){acc+=(d-v)*v**k*d**(m-k-1n);if(acc>actual)throw Error("partial gap");partial++;}if(acc!==actual)throw Error("gap");gap++;}return {gap,partial};}
