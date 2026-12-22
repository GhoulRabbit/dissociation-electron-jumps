// Exclusion of two Coulomb minima with one common occupied site.
// Compile with csc /checked+ /optimize+ Seven.cs or the Mono equivalent.
// The search works with closed intervals, including both endpoints at a split.
// Branching affects efficiency alone. There is no floating-point arithmetic.

using System;
using System.Collections.Generic;

static class Seven {
    // Inverse distances in units 1/U, squared distances in units 1/16384.
    const int U = 1 << 17, Limit = 8*U, N = 21;
    const long Scale = 16384L*U*U;
    // Vertices 0,1,2 are a,b,c and vertices 3,4,5,6 are the other four.
    static readonly int[] F = {3,4,5,6};
    static int E(int i, int j) {
        if (i==j) throw new Exception("diagonal");
        return i<j ? j*(j-1)/2+i : i*(i-1)/2+j;
    }
    static int X(int i) {return E(0,i);}
    static int Y(int i) {return E(1,i);}
    static int Z(int i) {return E(2,i);}
    static readonly int p=E(0,1), q=E(0,2), t=E(1,2);
    const int A=7, B=124;                 // bit masks for the two configurations
    static bool Has(int mask,int i) {return (mask & (1<<i)) != 0;}
    static int Size(int mask) {
        int n=0;
        for (;mask>0;mask &= mask-1) n++;
        return n;
    }
    static int[] Inside(int mask) {
        List<int> edges=new List<int>();
        for (int i=0;i<7;i++) if (Has(mask,i))
            for (int j=0;j<i;j++) if (Has(mask,j)) edges.Add(E(i,j));
        return edges.ToArray();
    }
    static int[] Between(int f,int g) {
        List<int> edges=new List<int>();
        for (int i=0;i<7;i++) if (Has(f,i))
            for (int j=0;j<7;j++) if (Has(g,j)) edges.Add(E(i,j));
        return edges.ToArray();
    }
    static int[] Join(params int[][] lists) {
        List<int> result=new List<int>();
        foreach (int[] ls in lists) result.AddRange(ls);
        return result.ToArray();
    }

    // A row has the meaning sum(plus) - sum(minus) >= rhs.
    sealed class Row {
        public int[] plus,minus;
        public int rhs;
    }
    static readonly List<Row> rows=new List<Row>();
    static void Add(int[] plus, int[] minus, int rhs) {
        var pos=new List<int>(plus);
        var neg=new List<int>();
        foreach (int e in minus) if (!pos.Remove(e)) neg.Add(e);
        rows.Add(new Row {plus=pos.ToArray(),minus=neg.ToArray(),rhs=rhs});
    }
    static readonly List<int[]> splits=new List<int[]>();
    static void Comparisons() {
        int[] a=Inside(A), b=Inside(B), twoA=Join(a,a), empty=new int[0];
        Add(new[]{t}, new[]{q},0);
        for(int i=3;i<6;i++) Add(new[]{Z(i)},new[]{Z(i+1)},0);
        Add(b,a,2*U);
        Add(a,b,-2*U);
        Add(empty,a,-U/2);
        for (int i=2;i<7;i++) {
            int[] row=Between(1<<i,B^(1<<i));
            Add(empty,row,-U);
            Add(row,twoA,0);
        }
        // Each four-point set costs at least alpha+1.
        for (int s=0;s<128;s++) if (Size(s)==4) Add(Inside(s),a,U);
        // Cut off a and an arbitrary subset of the four moving blue points.
        const int blue=120;
        for (int j=0;j<=blue;j+=8) {
            int[] left=Join(Between(2,j),Between(1,blue^j));
            Add(left,Join(new[]{p},Between(j,blue^j)),0);
            if (Size(j)==2) splits.Add(Join(Between(1,j),Between(2,blue^j)));
        }
        // Further consequences of the row and four-point inequalities.
        foreach (int i in F) {
            int[] rest=Between(1<<i,blue^(1<<i));
            Add(new[]{X(i),Y(i)},rest,0);
            for (int r=0;r<=1;r++) {
                int[] costs={p,E(1-r,2)};
                Add(new[]{E(r,i),Z(i)},costs,0);
                Add(Between(1<<r,blue^(1<<i)),Join(rest,Between(4,blue)),-U);
                foreach (int j in F) if(j!=i) {
                    int other=blue^(1<<i)^(1<<j);
                    Add(new[]{E(r,i),E(r,j),Z(j)},Join(costs,Between(1<<i,other)),0);
                }
            }
        }
    }
    static bool Narrow(Row row, int[] lo, int[] hi, ref bool changed) {
        int slack=-row.rhs;
        foreach(int e in row.plus) slack+=hi[e];
        foreach(int e in row.minus) slack-=lo[e];
        if (slack<0) return false;
        foreach(int e in row.plus) if(hi[e]-slack>lo[e]) {
            lo[e]=hi[e]-slack;
            changed=true;
        }
        foreach(int e in row.minus) if(lo[e]+slack<hi[e]) {
            hi[e]=lo[e]+slack;
            changed=true;
        }
        return true;
    }
    // Given w >= uv/(u+v), bound w below and each of u and v above.
    static bool Triangle(int w,int u,int v,int[] lo,int[] hi,ref bool changed) {
        int a=lo[u], b=lo[v], h=hi[w];
        long d=(long)a*b/(a+b);
        if (d>h) return false;
        if (d>lo[w]) {lo[w]=(int)d; changed=true;}
        if (a>h) {
            d=((long)a*h+a-h-1)/(a-h);
            if (d<b) return false;
            if (d<hi[v]) {hi[v]=(int)d; changed=true;}
        }
        if (b>h) {
            d=((long)b*h+b-h-1)/(b-h);
            if (d<a) return false;
            if (d<hi[u]) {hi[u]=(int)d; changed=true;}
        }
        return true;
    }
    static readonly List<int[]> triangles=new List<int[]>();
    static readonly int[] factor=new int[N];
    static int Propagate(int[] lo,int[] hi) {
        for (int k=0;k<10;k++) {
            bool changed=false;
            for (int j=1;j<N;j++) {
                int f=factor[j];
                if (hi[j]*f<lo[p]) return 1;
                if (lo[j]<lo[p]/f) {lo[j]=lo[p]/f; changed=true;}
                if (hi[p]>hi[j]*f) {hi[p]=hi[j]*f; changed=true;}
            }
            foreach(Row row in rows) if(!Narrow(row,lo,hi,ref changed)) return 2;
            foreach(int[] tri in triangles) {
                int a=tri[0],b=tri[1],c=tri[2];
                if (!Triangle(a,b,c,lo,hi,ref changed)
                    ||!Triangle(b,c,a,lo,hi,ref changed)
                    ||!Triangle(c,a,b,lo,hi,ref changed)) return 3;
            }
            if(!changed) break;
        }
        return 0;
    }

    sealed class Test {
        public int n,m;
        public int[] f,g,cross,boundary;
        public Test(int i,int j,bool jensen) {
            n=Size(i); m=Size(j);
            f=Inside(i); g=Inside(j); cross=Between(i,j);
            if(jensen) boundary=Between(i,B^i);
        }
    }
    static readonly List<Test> tests=new List<Test>();
    static void Geometry() {
        for(int j=0;j<7;j++) for(int i=0;i<j;i++) {
            factor[E(i,j)]=j<3 ? 10 : (i<2 ? 7 : (i==2 ? 17 : 14));
            for(int k=0;k<i;k++) triangles.Add(new[]{E(k,j),E(k,i),E(i,j)});
        }
        for(int i=1;i<128;i++) for(int j=1;j<128;j++) if ((i&j)==0) {
            if ((Size(i)==2 && Size(j)==2 && i<j) ||
                (Size(i)==3 && Size(j)==1)) tests.Add(new Test(i,j,false));
        }
        for(int i=1;i<128;i++) if ((i&B)==i && Size(i)>=3)
            for(int j=1;j<=A;j++) if ((i&j)==0) tests.Add(new Test(i,j,true));
    }
    static long Sum(int[] es,long[] values) {
        long sum=0;
        foreach (int i in es) sum+=values[i];
        return sum;
    }
    static long[] lower=new long[N], upper=new long[N];
    static int Discard(int[] lo,int[] hi) {
        foreach(int[] part in splits) {
            bool close=true;
            foreach(int i in part) if(lo[i]<6*hi[p]) close=false;
            if(close) return 4;
        }
        for (int i=0;i<N;i++) {
            // A clipped inverse distance equal to Limit gives no positive
            // lower bound on the original squared distance.
            lower[i]=hi[i]==Limit ? 0 : Scale/((long)hi[i]*hi[i]);
            long d=(long)lo[i]*lo[i];
            upper[i]=(Scale+d-1)/d;
        }
        foreach (Test s in tests) {
            long f;
            if (s.boundary==null) f=Sum(s.f,lower);
            else {
                long budget=s.n*U;
                foreach(int i in s.boundary) budget-=lo[i];
                if(budget<=0) return 5;
                long k=s.f.Length;
                f=4*k*k*k*Scale/(budget*budget);
            }
            if(s.m*s.m*f+s.n*s.n*Sum(s.g,lower)>s.n*s.m*Sum(s.cross,upper))
                return s.boundary==null ? 6 : 7;
        }
        return 0;
    }

    static long nodes=0;
    static int depth=0;
    static long[] reasons=new long[8];
    static void Visit(int[] lo,int[] hi,int level) {
        nodes++;
        depth=Math.Max(depth,level);
        int why=Propagate(lo,hi);
        if (why==0) why=Discard(lo,hi);
        if (why>0) {reasons[why]++;return;}
        // Pick a wide coordinate. All candidates are checked even in a tie.
        int e=-1;
        long num=-1,den=1;
        for(int j=0;j<7;j++) for(int i=0;i<j;i++) {
            int h=E(i,j),gap=hi[h]-lo[h];
            if(gap<2) continue;
            if(j>=3 && i<2) gap=Math.Max(0,Math.Min(U,hi[h])-lo[h]);
            long a=gap*(j<3 ? 16 : (i==2 ? 12 : (i<2 ? 8 : 1)));
            long b=lo[h]+U/10;
            if(a*den>num*b) {num=a;den=b;e=h;}
        }
        if(e<0 || level>=180) throw new Exception("unresolved box");
        int mid=(lo[e]+hi[e])/2;
        if(hi[e]>U && lo[e]<U-1) mid=(lo[e]+U)/2;
        if(mid<=lo[e] || mid>=hi[e]) throw new Exception("bad split");
        int[] h1=(int[])hi.Clone(), l2=(int[])lo.Clone();
        h1[e]=l2[e]=mid;
        Visit(lo,h1,level+1);
        Visit(l2,hi,level+1);
    }

    static void Main() {
        Comparisons();
        Geometry();
        int[] lo=new int[N],hi=new int[N];
        for(int j=0;j<7;j++) for(int i=0;i<j;i++) {
            int d=E(i,j);
            lo[d]=(U/1024)/factor[d];
            hi[d]=j<3 ? U/2 : (i<2 ? Limit : U);
        }
        lo[p]=U/1024;
        Visit(lo,hi,0);
        long leaves=0;
        foreach(long v in reasons) leaves+=v;
        if(nodes!=2*leaves-1) throw new Exception("incomplete tree");
        Console.WriteLine("Common point: {0} terminal boxes, depth {1}.",leaves,depth);
        Console.WriteLine("Discards (1..7): "+String.Join(", ",reasons).Substring(3));
        Console.WriteLine("Integer exclusion passed.");
    }
}
