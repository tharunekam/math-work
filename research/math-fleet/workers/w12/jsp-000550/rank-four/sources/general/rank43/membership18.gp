\\ Certify the even-valuation condition directly with exact principal ideals.
{
for(i=1,#gen18,my(facts=idealfactor(m18,gen18[i]));for(j=1,matsize(facts)[1],if(!setsearch(qs,facts[j,1].p) && facts[j,2]%2,error("outside-S parity failed at ",i)));print("verified member ",i," prime ideal factors ",matsize(facts)[1]));
}
