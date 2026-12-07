function markedRotationRates(){
 const p=5847n,q=10000n,C=184470n,terms=40;
 const eNum=2n*q,eDen=p;let fact=1n;for(let i=1;i<=terms;i++)fact*=BigInt(i);
 const den=eDen**BigInt(terms)*fact;let num=0n,f=1n;for(let i=0;i<=terms;i++){if(i)f*=BigInt(i);num+=eNum**BigInt(i)*eDen**BigInt(terms-i)*(fact/f);}
 if(p*num*num<=(C-p)*num*den+p*den*den)throw Error('marked norm budget');
 const S=10n**16n;let ln2=0n;for(let j=0;j<25;j++){const k=BigInt(2*j+1);ln2+=2n*S/(k*3n**k);}
 if(p*ln2*100000n<=40528n*q*S)throw Error('multiplicity exponent');
 return {diameterBudgetPer10000:Number(C),rotationLowerPer10000:Number(p),logTwoLowerScaled16:String(ln2),markedSpellingExponentPer100000:40528,expTaylorTerms:terms,logSeriesTerms:25};
}
console.log(JSON.stringify(markedRotationRates(),null,2));
