// Independent proof of failure for all listed n. No large primality claims.
using System;
using System.Collections.Generic;
using System.Numerics;

public static class StrictRecheck
{
    public static void Run(string[] expected)
    {
        const int limit = 250000;
        var composite = new bool[limit+1];
        composite[0] = composite[1] = true;
        for (int i = 2; i*i <= limit; i++)
            if (!composite[i])
                for (int j = i*i; j <= limit; j += i) composite[j] = true;

        // Q(x) E(x) = E(x^2). Initialize with coefficients of E(x^2).
        var parts = new BigInteger[limit+1];
        parts[0] = 1;
        for (int j = 1; j*(3*j-1) <= limit; j++)
        {
            int a = j*(3*j-1), b = a+2*j;
            parts[a] = (j % 2 == 1 ? -1 : 1);
            if (b <= limit) parts[b] = parts[a];
        }
        var survivors = new List<int>();
        for (int t = 1; t < limit; t++)
        {
            BigInteger v = parts[t];
            for (int j = 1; j*(3*j-1)/2 <= t; j++)
            {
                int a = j*(3*j-1)/2, b = a+j;
                if (j % 2 == 1)
                {
                    v += parts[t-a];
                    if (b <= t) v += parts[t-b];
                }
                else
                {
                    v -= parts[t-a];
                    if (b <= t) v -= parts[t-b];
                }
            }
            parts[t] = v;
            if (composite[t-1] || composite[t+1]) continue;
            if (v < 2) throw new ArithmeticException();
            if (BigInteger.ModPow(2, v, v+1) == 1) survivors.Add(t);
        }
        Console.WriteLine("Possible centers after Fermat screening: " + survivors.Count);

        var phi = new int[limit+1];
        for (int i = 1; i <= limit; i++) phi[i] = i;
        for (int p = 2; p <= limit; p++)
            if (!composite[p])
                for (int j = p; j <= limit; j += p) phi[j] -= phi[j]/p;

        var pass = new bool[limit+1];
        foreach (int t in survivors) pass[t] = true;
        int prev = 75, examples = 0;
        long pairs = 0;
        foreach (string line in expected)
        {
            int n = int.Parse(line);
            if (n <= prev || n > limit) throw new ArithmeticException();
            prev = n;
            for (int k = 1; k < n; k++)
            {
                pairs++;
                int m = n-k;
                if (phi[m] % 2 == 1) continue;
                int t = phi[k] + phi[m]/2;
                if (pass[t]) throw new Exception("Possible representation at n=" + n);
            }
            if (n != 391) examples++;
        }
        if (examples != 561 || expected.Length != 562) throw new ArithmeticException();
        Console.WriteLine("Checked " + pairs + " ordered pairs.");
        Console.WriteLine("PASS. The 561 nonexcluded failures are genuine.");
    }
}
